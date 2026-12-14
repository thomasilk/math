import MathLab.DelayPower
import MathLab.DelaySource

/-! Computing all measured moments and the upper bound for the lower limit in the equality example. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

def device (d : ℕ) := shift (d+1) 1

theorem measure (d j k : ℕ) (hj : j ≤ d) :
    observe (((device d ^(d+1))^k) ((device d ^j) (feed d))) =
      (k.factorial:ℂ)⁻¹ * feed d ((d+1)*k+j) := by
  rw [← mul_apply_eq_comp, ← pow_mul, ← pow_add, device, observe_power, heights,
    Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt (by omega : j < d+1),
    add_zero, pow_one, Complex.ofReal_inv, Complex.ofReal_natCast]

theorem measure_off (d : ℕ) {j : ℕ} (hj : j < d) (k : ℕ) :
    observe (((device d ^(d+1))^k) ((device d ^j) (feed d))) = 0 := by
  rw [measure d j k hj.le, feed_off hj, mul_zero]

theorem measure_on (d k : ℕ) :
    observe (((device d ^(d+1))^k) ((device d ^d) (feed d))) =
      (-1:ℂ)^k / (k+1).factorial := by
  rw [measure d d k le_rfl, feed_on, Nat.factorial_succ]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem measured_first (d : ℕ) : observe ((device d^d) (feed d)) = 1 := by
  have he := measure_on d 0
  rw [pow_zero, one_apply_eq_self] at he
  simpa using he

theorem measured_earlier (d : ℕ) (j : ℕ) (hj : j < d) :
    observe ((device d^j) (feed d)) = 0 := by
  have he := measure_off d hj 0
  rwa [pow_zero, one_apply_eq_self] at he

theorem block_norm (d n : ℕ) : ‖(device d ^(d+1))^n‖ = (n.factorial:ℝ)⁻¹ := by
  rw [← pow_mul, device, power_norm, heights, Nat.mul_div_cancel_left _ (Nat.succ_pos d), pow_one]

theorem rate_upper (d : ℕ) : lowerRate (device d ^(d+1)) ≤ ENNReal.ofReal (Real.exp 1) := by
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply ENNReal.ofReal_le_ofReal
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos 1).le
  rw [← power_rate _ hn, block_norm, ← div_eq_mul_inv, ← Real.exp_nat_mul, mul_one]
  exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) _

end MathLab.Delay
