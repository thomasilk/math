import MathLab.DelayShift

/-! The product of consecutive weights telescopes. A single supported vector attains the norm of every power. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

def spike (k : ℕ) : Seqs where
  toFun n := if n = k then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [hn.ne']

theorem spike_norm (k : ℕ) : ‖spike k‖ ≤ 1 := by
  apply sup_bound zero_le_one
  intro i
  change ‖if i = k then (1:ℂ) else 0‖ ≤ 1
  split <;> simp

theorem shift_power (m p k : ℕ) (x : Seqs) (i : ℕ) :
    (shift m p ^ k) x i = ↑(heights m p i / heights m p (i+k)) * x (i+k) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_apply_eq_self, add_zero, div_self (heights_pos m p i).ne', ofReal_one,
      one_mul]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_apply, ih, weight, show i+1+k = i+(k+1) by omega,
      ← mul_assoc, ← ofReal_mul, div_mul_div_cancel₀ (heights_pos m p (i+1)).ne']

theorem observe_power (m p k : ℕ) (x : Seqs) :
    observe ((shift m p ^ k) x) = ↑((heights m p k)⁻¹) * x k := by
  change ((shift m p)^k) x 0 = _
  rw [shift_power, zero_add, heights_zero, one_div]

theorem power_norm (m p k : ℕ) : ‖(shift m p)^k‖ = (heights m p k)⁻¹ := by
  have hk := heights_pos m p k
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    apply sup_bound (by positivity)
    intro i
    have hi := heights_pos m p i
    have hn := heights_pos m p (i+k)
    rw [shift_power, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul _ (pointwise x _) (norm_nonneg _) (by positivity)
    rw [← one_div, div_le_div_iff₀ hn hk, one_mul]
    exact heights_add m p i k
  · have he := (pointwise (((shift m p)^k) (spike k)) 0).trans
      (((shift m p)^k).le_opNorm (spike k))
    have hz : spike k k = 1 := by change (if k = k then (1:ℂ) else 0) = _; simp
    rw [shift_power, zero_add, heights_zero, one_div, hz, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)] at he
    exact he.trans (mul_le_of_le_one_right (norm_nonneg _) (spike_norm k))

theorem observe_ne : observe ≠ 0 := by
  intro he
  have hv : spike 0 0 = 0 := DFunLike.congr_fun he (spike 0)
  change (if 0 = (0:ℕ) then (1:ℂ) else 0) = 0 at hv
  simp at hv

end MathLab.Delay
