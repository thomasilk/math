module

public import MathLab.RecoverCharge

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s t : Finset K} {W : Reports K I} {r : I → ℤ} {d e : ℤ} {y : K}

/-- Clear the same polynomial in every coordinate of one side of a pairing. -/
theorem pair_scale (p : K[X]) (g f : Curve K I) :
    (∑ i, (p * g i) * f i) = p * ∑ i, g i * f i := by
  simp only [mul_sum,mul_assoc]

/-- The rational motion annihilated by a specified collection of checks. -/
def through (B : Submodule K (Curve K I)) : Motion K I where
  vectors :=
    { carrier := {f | ∀ g ∈ B, ∑ i, g i * f i = 0}
      zero_mem' := fun g _ => by simp
      add_mem' := by
        intro x z hx hz g hg
        simp only [Pi.add_apply,mul_add,sum_add_distrib,hx g hg,hz g hg,add_zero]
      smul_mem' := by
        intro c x hx g hg
        simp only [Pi.smul_apply, Polynomial.smul_eq_C_mul,mul_left_comm _ (C c)]
        rw [← mul_sum, hx g hg, mul_zero] }
  cancel := by
    intro p hp f
    change (∀ g ∈ B, ∑ i, g i * (p * f i) = 0) ↔ ∀ g ∈ B, ∑ i, g i * f i = 0
    simp only [mul_left_comm _ p,← mul_sum,mul_eq_zero,or_iff_right hp]

def best (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) : Motion K I :=
  through (fits s (tests W) (-r) ((s.card:ℤ)-1-d))

theorem contains (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    fits s W r d ≤ (best s W r d).vectors := by
  intro f hf g hg
  obtain ⟨a,b⟩ := mem_fits.mp hf
  obtain ⟨c,l⟩ := mem_fits.mp hg
  exact root_test s a c (fun x hx => mem_perp.mp (l x hx) _ (b x hx)) (by omega)

theorem value_kills {f : Curve K I} {B : Submodule K (Curve K I)}
    (hf : f ∈ (through B).vectors) {g : Curve K I} (hg : g ∈ B ∨ shift I y g ∈ B) :
    (∑ i, atPoint y g i * atPoint y f i) = 0 := by
  have he : (∑ i, g i * f i) = 0 := by
    rcases hg with hg|hg
    · exact hf _ hg
    have hz := hf _ hg
    change (∑ i, ((X-C y) * g i) * f i) = 0 at hz
    rw [pair_scale, mul_eq_zero, or_iff_right (X_sub_C_ne_zero y)] at hz
    exact hz
  simpa [eval_finsetSum] using congrArg (Polynomial.eval y) he

omit [Fintype I] in
theorem erase_to_shift {g : Curve K I} (hg : g ∈ fits (s.erase y) W r (d-1)) :
    shift I y g ∈ fits s W r d :=
  (show shift I y g ∈ fits s W r d ⊓ LinearMap.ker (atPoint y) by
    rw [shift_kernel]; exact ⟨g,hg,rfl⟩).1

theorem best_upper (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) (y : K) :
    (best s W r d).plane y ≤ fiber s W r y d := by
  rw [← perp_perp (fiber _ _ _ _ _),← dual, perp_swap]
  unfold fiber
  refine sup_le ?_ ?_
  · rintro _ ⟨g,hg,rfl⟩
    refine mem_perp.mpr ?_
    rintro _ ⟨f,hf,rfl⟩
    exact value_kills hf (Or.inl hg)
  · rintro _ ⟨g,hg,rfl⟩
    refine mem_perp.mpr ?_
    rintro _ ⟨f,hf,rfl⟩
    exact value_kills hf (Or.inr (erase_to_shift hg))

end MathLab.Recovery

