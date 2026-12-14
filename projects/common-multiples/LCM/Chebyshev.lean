import LCM.Thirty
import LCM.Endpoint

/-!
A numerical form of Chebyshev's lower bound. The only logarithm
that needs a decimal estimate is log 2, supplied by Mathlib.
-/
noncomputable section
namespace LCM
open Real Chebyshev

def slope : ℝ := log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30

theorem slope_lower : (91:ℝ)/100 ≤ slope := by
  have ha := log_le_log (by positivity) (show (2:ℝ)^19 ≤ 3^12 by norm_num)
  have hb := log_le_log (by positivity) (show (2:ℝ)^23 ≤ 5^10 by norm_num)
  simp only [log_pow] at ha hb
  norm_num only [Nat.cast_ofNat] at ha hb
  unfold slope
  rw [show (30:ℝ) = 2*3*5 by norm_num, log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

theorem ratio_lower {x : ℝ} (hx : 30 ≤ x) :
    slope*x - 5*log x - 1 ≤ ratio x := by
  have hp : 0 < x := by linarith
  have h (a : ℝ) (ha : 1 ≤ a) : log (x/a) ≤ log x :=
    log_le_log (by positivity) (div_le_self hp.le ha)
  have h30 := (factorial_bounds (by linarith : 1 ≤ x/30)).1
  have h2 := (factorial_bounds (by linarith : 1 ≤ x/2)).2
  have h3 := (factorial_bounds (by linarith : 1 ≤ x/3)).2
  have h5 := (factorial_bounds (by linarith : 1 ≤ x/5)).2
  have ht := (factorial_bounds (by linarith : 1 ≤ x)).1
  have h30' := h 30 (by norm_num)
  have h2' := h 2 (by norm_num)
  have h3' := h 3 (by norm_num)
  have h5' := h 5 (by norm_num)
  rw [log_div hp.ne' (by norm_num)] at h30 h30' h2 h2' h3 h3' h5 h5'
  unfold slope ratio
  linarith

theorem prime_lower {x : ℝ} (hx : 30 ≤ x) :
    91/100*x - 5 * log x - 1 ≤ psi x := by
  refine le_trans ?_ ((ratio_lower hx).trans (ratio_le x))
  linarith only [mul_le_mul_of_nonneg_right slope_lower (by linarith : 0 ≤ x)]

theorem log_fourth {n : ℝ} (hn : 64 ≤ n) : log (n^2/2) ≤ n/4 := by
  have hp : 0 < n := by linarith
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < n/2^4)
  rw [log_div hp.ne' (by norm_num), log_pow] at ht
  rw [log_div (by positivity) (by norm_num), log_pow]
  norm_num only [Nat.cast_ofNat] at ht ⊢
  linarith [Real.log_two_lt_d9]

theorem strong_endpoint {n : ℝ} (hn : 64 ≤ n) :
    121/500*n^2 + 22/5*n + log 2 * n^2 / 6 < psi (n^2/2) := by
  have ht := prime_lower (by nlinarith : 30 ≤ n^2/2)
  have hu : log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  nlinarith only [hn, ht, log_fourth hn, mul_le_mul_of_nonneg_right hu (sq_nonneg n),
    mul_nonneg (sub_nonneg.mpr hn) (by linarith : 0 ≤ n)]

end LCM

