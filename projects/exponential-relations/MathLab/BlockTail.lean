module

public import MathLab.BlockSlope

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

variable {x : ℝ}

def rest (x : ℝ) (n : ℕ) := ∑' j, term x (j+(n+2))

theorem shift (x : ℝ) (j n : ℕ) : x^(j+(n+2)+1) = x^j * x^(n+3) := by
  rw [← pow_add,show j+(n+2)+1=j+(n+3) by omega]

theorem tail_term (hx : 0 < x) (hu : x < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => term x (j+(n+2)) / x^(n+3)) atTop (𝓝 (x^j)) := by
  let q (n : ℕ) := x^(j+(n+2)+1)
  have ht : Tendsto q atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (pow_pos hx _).ne'⟩
    have hv := ((tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hu).comp
      (tendsto_add_atTop_nat 3)).const_mul (x^j)
    simpa only [Function.comp_def,mul_zero,← shift] using hv
  have hs := ((hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)).comp ht).const_mul (x^j)
  rw [Real.exp_zero,mul_one] at hs
  apply hs.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,slope_def_field,Real.exp_zero,sub_zero,term]
  unfold q
  rw [shift]
  field_simp

theorem tail_bound (hx : 0 < x) (hu : x < 1) (j n : ℕ) :
    ‖term x (j+(n+2)) / x^(n+3)‖ ≤ Real.exp 1 * x^j := by
  have hv := pow_pos hx (n+3)
  rw [Real.norm_of_nonneg (div_nonneg (term_nonneg _ hx.le) hv.le),div_le_iff₀ hv]
  rw [mul_assoc,← shift]
  exact exp_bound (pow_pos hx _).le (pow_le_one₀ hx.le hu.le)

/-- A geometric series is the leading term of the discarded tail. -/
theorem tail_limit (hx : 0 < x) (hu : x < 1) :
    Tendsto (fun n : ℕ => rest x n / x^(n+3)) atTop (𝓝 ((1-x)⁻¹)) := by
  let f (n j : ℕ) := term x (j+(n+2)) / x^(n+3)
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun j => x^j)
    ((summable_geometric_of_lt_one hx.le hu).mul_left (Real.exp 1))
    (tail_term hx hu) (Eventually.of_forall fun n j => tail_bound hx hu j n)
  simpa only [f,tsum_div_const,tsum_geometric_of_lt_one hx.le hu,rest] using h

end Series

end MathLab.Blocks

