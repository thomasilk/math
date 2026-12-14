module

public import MathLab.BlockExtension

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Outer (still still_apply)
namespace Form
variable (p : Form I) (q : Form J)

/-- If q has appeared after adjoining p, the roles can be reversed.
This also supplies rational expressions for both sets of inputs. -/
theorem mutual_inputs (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (hp : p.t ∉ K) (hq : q.t ∉ K) (h : q.t ∈ p.extend K) :
    (∀ j, q.z j ∈ p.enlarge M) ∧ ∀ i, p.z i ∈ q.enlarge M := by
  have hh := q.collapse hd (p.rigid_extend hd r hk hp) (p.extend_full K) h
  refine ⟨hh,p.collapse hd (q.rigid_extend hd r hk hq) (q.extend_full K) ?_⟩
  by_contra hn
  obtain ⟨c,hc,g,he⟩ := hh q.k
  have hu : (∑ i, g i • p.z i) ∈ q.extend K := by
    rw [eq_sub_of_add_eq' he.symm]
    exact (q.extend K).sub_mem (q.main_mem K) (q.le_extend K (r.inside hc))
  have hg := p.independent (q.extend_full K) hn g hu
  simp only [hg,zero_smul,Finset.sum_const_zero,add_zero] at he
  exact hq (he.symm ▸ r.inside hc : q.z q.k ∈ K)

theorem stationary (r : Rigid M K) (h : ∀ j, q.z j ∈ p.enlarge M) (d : still K)
    (ht : d.val p.t = 0) : d.val q.t = 0 :=
  p.by_parts d.val.toLinearMap.toAddMonoidHom
    (fun _ hx => still_apply d (r.inside hx)) (p.moves ht) _ (h q.k)

theorem output_rate {d : Delta} (ht : d p.t = 0) (i : I) : rate d (p.z i) = d (p.u i) / p.u i := by
  change d (exp (p.z i)) / exp (p.z i) = _
  rw [p.du ht,u]
  exact (mul_div_mul_left _ _ (p.nz i)).symm

/-- A rational input expression modulo M induces the same combination
of logarithmic output rates for derivations fixing K and the input. -/
theorem rate_matrix (r : Rigid M K) (hq : q.t ∉ K)
    (h : ∀ j, q.z j ∈ p.enlarge M) :
    ∃ b : J → I → ℚ, (∃ j i, b j i ≠ 0) ∧
      ∀ d : still K, d.val p.t = 0 → ∀ j, d.val (q.u j) / q.u j =
        ∑ i, b j i • (d.val (p.u i) / p.u i) := by
  have he (j : J) : ∃ c ∈ M, ∃ f : I → ℚ, q.z j = c + ∑ i, f i • p.z i := h j
  choose c hc b hb using he
  refine ⟨b,?_,?_⟩
  · by_contra! h0
    have hh := hb q.k
    simp only [h0,zero_smul,Finset.sum_const_zero,add_zero] at hh
    exact hq (hh.symm ▸ r.inside (hc q.k) : q.z q.k ∈ K)
  · intro d ht j
    have hh : rate d.val (c j) = 0 := by
      change d.val (exp (c j)) / exp (c j) = 0
      rw [still_apply d (r.outputs _ (hc _)),zero_div]
    rw [← q.output_rate (p.stationary q r h d ht),hb,map_add,hh,zero_add,map_sum]
    simp only [map_rat_smul,p.output_rate ht]

end Form
end MathLab.Blocks

