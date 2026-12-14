module

public import MathLab.BlockFinite
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}



namespace Series
open Filter Topology

/-- Tannery's theorem for the moving finite sum with n+2 entries. -/
theorem sum_limit {f : ℕ → ℕ → ℝ} {g b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j)))
    (hf : ∀ n j, ‖f n j‖ ≤ b j) :
    Tendsto (fun n => ∑ j ∈ Finset.range (n+2), f n j) atTop (𝓝 (∑' j, g j)) := by
  let u (n j : ℕ) := if j < n+2 then f n j else 0
  have hu (j : ℕ) : Tendsto (fun n => u n j) atTop (𝓝 (g j)) := by
    apply (h j).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [u,show j < n+2 by omega]
  have hw : ∀ᶠ n in atTop, ∀ j, ‖u n j‖ ≤ b j := by
    refine Eventually.of_forall fun n j => ?_
    unfold u
    split
    · exact hf n j
    · simpa only [norm_zero] using (norm_nonneg (f n j)).trans (hf n j)
  refine (tendsto_tsum_of_dominated_convergence hb hu hw).congr' (Eventually.of_forall fun n => ?_)
  change ∑' j, u n j = ∑ j ∈ Finset.range (n+2), f n j
  rw [tsum_eq_sum (s := Finset.range (n+2)) (fun j hj => by
    simp [u,mt Finset.mem_range.mpr hj])]
  exact Finset.sum_congr rfl (fun j hj => by simp [u,Finset.mem_range.mp hj])

variable {x b : ℝ}

theorem exp_bound (hx : 0 ≤ x) (hu : x ≤ 1) : Real.exp x - 1 ≤ Real.exp 1 * x := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  have hh := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) hx
  linarith

theorem term_nonneg (j : ℕ) (hx : 0 ≤ x) : 0 ≤ term x j :=
  sub_nonneg.mpr (Real.one_le_exp (pow_nonneg hx _))

theorem term_bound (hx : 0 ≤ x) (h : x ≤ b) (hb : b ≤ 1) (j : ℕ) :
    term x j ≤ Real.exp 1 * b^j := by
  have hu := h.trans hb
  exact (exp_bound (pow_nonneg hx (j+1)) (pow_le_one₀ hx hu)).trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hx hu (Nat.le_succ j)).trans
      (pow_le_pow_left₀ hx h j)) (Real.exp_pos _).le)

theorem summable (hx : 0 ≤ x) (hu : x < 1) : Summable (term x) :=
  Summable.of_nonneg_of_le (fun j => term_nonneg j hx) (term_bound hx le_rfl hu.le)
    ((summable_geometric_of_lt_one hx hu).mul_left _)

end Series
end MathLab.Blocks

