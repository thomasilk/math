module

public import MathLab.BlockTail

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

variable {r : ℝ} (hr : r ≤ 1)

theorem identity (n : ℕ) :
    (secants hr n - r) * (root hr n - rho hr) = rest (rho hr) n := by
  have ht : (∑ j ∈ Finset.range (n+2), term (rho hr) j) + rest (rho hr) n =
      1 + r * rho hr :=
    ((summable (rho_nonneg hr) (rho_lt_one hr)).sum_add_tsum_nat_add (n+2)).trans (fixed hr)
  have h0 := sub_ne_zero.mpr (rho_below hr n).ne'
  rw [sub_mul,secants,Finset.sum_mul]
  simp only [div_mul_cancel₀ _ h0]
  rw [Finset.sum_sub_distrib,equation]
  linarith

theorem secants_pos (n : ℕ) : 0 < secants hr n - r := by
  have hp := (summable (rho_nonneg hr) (rho_lt_one hr))
  have hh := (summable_nat_add_iff (n+2)).mpr hp
  have hu : 0 < rest (rho hr) n :=
    (term_pos _ (rho_pos hr)).trans_le (hh.le_tsum 0 (fun _ _ => term_nonneg _ (rho_nonneg hr)))
  rw [← identity] at hu
  exact pos_of_mul_pos_left hu (sub_pos.mpr (rho_below hr n)).le

theorem denominator : 0 < derivative (rho hr) - r :=
  sub_pos.mpr (hr.trans_lt (lower (rho_pos hr) (rho_lt_one hr)))

/-- The exact first-order error law. There are m=n+2 terms, and the
first missing power is m+1=n+3. -/
theorem law :
    Tendsto (fun n : ℕ => (root hr n - rho hr) / rho hr ^ (n+3)) atTop
      (𝓝 (1 / ((1 - rho hr) * (derivative (rho hr) - r)))) := by
  have h := (tail_limit (rho_pos hr) (rho_lt_one hr)).div
    ((secant_limit hr).sub_const r) (denominator hr).ne'
  have he : (1 - rho hr)⁻¹ / (derivative (rho hr) - r) =
      1 / ((1 - rho hr) * (derivative (rho hr) - r)) := by
    rw [one_div,mul_inv,div_eq_mul_inv]
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply]
  rw [← identity]
  have ht := (secants_pos hr n).ne'
  have hu := pow_ne_zero (n+3) (rho_pos hr).ne'
  field_simp

end Series

end MathLab.Blocks

