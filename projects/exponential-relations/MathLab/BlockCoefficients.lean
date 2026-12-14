module

public import MathLab.BlockPowerTest

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Form
variable (p : Form I)

/-- All elements of L and everything algebraic over L(t) have this
property. It is exactly the condition used by the comparison below. -/
def stable (x : ℂ) : Prop := ∀ d : Outer.still Outer.L, d.val p.t = 0 → d.val x = 0

/-- Uniqueness of the normalized coefficients persists for any
alternative weights fixed under motions of the outputs. -/
theorem weights (hd : Discrepancy) {g : I → ℂ} (hg : ∀ i, p.stable (g i))
    (h : ∑ i, g i * p.u i = 1) (i : I) : g i = 1 := by
  have hc (j : I) : g i = g j := by
    obtain ⟨d,ht,he⟩ :=
      p.vary hd (Outer.L_rigid hd) Outer.tower_full (p.outside hd) i j
    have h0 (k : I) : d.val (g k) = 0 := hg k d ht
    have hu := congrArg d.val h
    simp only [map_sum,d.val.leibniz,h0,smul_eq_mul,he,
      d.val.map_one_eq_zero] at hu
    simpa [step,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using hu
  calc
    _ = g i * ∑ j, p.u j := by rw [p.sum_u,mul_one]
    _ = ∑ j, g i * p.u j := Finset.mul_sum ..
    _ = ∑ j, g j * p.u j := Finset.sum_congr rfl fun j _ => by rw [hc j]
    _ = 1 := h

theorem coefficients (hd : Discrepancy) {b : I → ℂ} (hb : ∀ i, p.stable (b i))
    (h : ∑ i, b i * exp (p.z i) = 1) : p.a = b := by
  let g i := b i / p.a i
  have hg (i : I) : p.stable (g i) :=
    fun d ht => (constants d.val).div_mem (hb i d ht) (p.fixed_coeff ht i)
  have he : ∑ i, g i * p.u i = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    unfold g u
    rw [← mul_assoc,div_mul_cancel₀ _ (p.nz i)]
  funext i
  have hh : b i / p.a i = 1 := p.weights hd hg he i
  exact ((div_eq_one_iff_eq (p.nz i)).mp hh).symm

end Form

omit [Fintype I] [Fintype J] in
theorem matching {S : Type} {e : I → S} {f : J → S} (he : Function.Injective e)
    (hf : Function.Injective f) (h : Set.range e = Set.range f) :
    ∃ σ : I ≃ J, ∀ i, e i = f (σ i) := by
  let σ := (Equiv.ofInjective e he).trans (Set.equivOfEq h)
  refine ⟨σ.trans (Equiv.ofInjective f hf).symm,?_⟩
  intro i
  exact congrArg Subtype.val ((Equiv.ofInjective f hf).apply_symm_apply (σ i)).symm

namespace Powers
variable (p : Powers I) (q : Powers J)

/-- The input determines both the support and every coefficient. -/
theorem uniqueness (hd : Discrepancy) (h : p.x = q.x) :
    ∃ σ : I ≃ J, ∀ i, p.e i = q.e (σ i) ∧ p.a i = q.a (σ i) := by
  obtain ⟨σ,hσ⟩ := matching p.injective q.injective (p.exponents_eq q hd h)
  have ht : ∑ i, q.a (σ i) * exp (p.x ^ p.e i) = 1 := by
    refine Eq.trans (Fintype.sum_equiv σ _ _ (fun i => ?_)) q.total
    rw [h,hσ]
  have hb (i : I) : (p.form hd).stable (q.a (σ i)) := by
    intro d hd0
    rw [p.main,h] at hd0
    exact transfer (full_constants d.val) hd0 (q.alg (σ i))
  have hh : p.a = fun i => q.a (σ i) := (p.form hd).coefficients hd hb ht
  exact ⟨σ,fun i => ⟨hσ i,congrFun hh i⟩⟩

end Powers

end MathLab.Blocks

