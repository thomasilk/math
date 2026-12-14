import LCM.Boxes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Explicit allowances for the omitted endpoint in a left Riemann sum.
The constants are deliberately rounded in the unfavorable direction.
-/
noncomputable section
namespace LCM
open Chebyshev Real MeasureTheory Questions


theorem log_two_pi_le : log (2 * π) ≤ 2 := by
  apply (Real.log_le_iff_le_exp (by positivity)).2
  rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2]

theorem log_div_sq {n : ℝ} (hn : 64 ≤ n) : 7 ≤ log (n^2/2) := by
  have ha : (2:ℝ)^11 ≤ n^2/2 := by nlinarith
  have hl := Real.log_le_log (by positivity) ha
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_gt_d9]

theorem log_ratio {x : ℝ} (hx : 0 < x) (h : 7 ≤ log (x/2)) :
    log x ≤ 11/10 * log (x/2) := by
  rw [Real.log_div hx.ne' (by norm_num)] at h ⊢
  linarith [Real.log_two_lt_d9]

theorem endpoint_log {n : ℝ} (hn : 64 ≤ n) :
    log (n^2/2 + 2) ≤ n := by
  have hp : 0 < n := by linarith
  have ha : n^2/2 + 2 ≤ n^2 := by nlinarith
  have hl := Real.log_le_log (by positivity) ha
  rw [Real.log_pow] at hl
  have hr := Real.log_le_sub_one_of_pos (by positivity : 0 < n/2)
  rw [Real.log_div hp.ne' (by norm_num)] at hr
  norm_num at hl
  linarith [Real.log_two_lt_d9]

theorem endpoint {n : ℝ} (hn : 64 ≤ n) :
    121/500*n^2 + 22/5*n < psi (n^2/2) := by
  have he := psi_ge' (by positivity : 0 ≤ n^2/2)
  have hlo : (2:ℝ)/3 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : 0 ≤ n^2/2 - 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hlo hpos
  nlinarith [endpoint_log hn, mul_nonneg (sub_nonneg.mpr hn) (by linarith : 0 ≤ n)]

theorem pass {n : ℕ} (hn : 64 ≤ n)
    (h : deficit ((n:ℝ)^2) ≤ 121/500*n + 22/5) : Greater n := by
  have hn' : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have he := endpoint hn'
  have hb := (boxes (n := n) (by omega)).1
  apply (greater_iff n).2
  unfold deficit at h
  nlinarith only [hb, he, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end LCM

