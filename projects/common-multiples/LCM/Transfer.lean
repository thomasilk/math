import LCM.Boxes

/-!
The product inequality at large integers gives a one-sided estimate
at every real scale. The monotonicity needed here belongs to the average.
-/
noncomputable section
namespace LCM
open Chebyshev Real MeasureTheory Questions


theorem psi_seven {x : ℝ} (hx : 0 ≤ x) : psi x ≤ 7 * x := by
  refine (psi_le_const_mul_self hx).trans (mul_le_mul_of_nonneg_right ?_ hx)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem square_deficit {n : ℕ} (hn : 0 < n) (hg : Greater n) :
    deficit ((n:ℝ)^2) ≤ 7*n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := (greater_iff n).1 hg
  have hp := psi_seven (sq_nonneg (n:ℝ))
  have hb := (boxes hn).2
  apply le_of_mul_le_mul_left _ hn'
  unfold deficit
  nlinarith only [h, hb, hp]

theorem all_deficits {N : ℕ} (hg : ∀ n : ℕ, N ≤ n → Greater n) {x : ℝ} (hx : 1 ≤ x) :
    deficit x ≤ ((N:ℝ) + 10) * √x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hr : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt hx
  have hs := Real.sq_sqrt hx0
  let n := ⌊√x⌋₊
  have hn : (n:ℝ) ≤ √x := Nat.floor_le (sqrt_nonneg _)
  have ht : √x < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hn' : 0 < n := by
    exact Nat.floor_pos.mpr hr
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hl : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  by_cases hN : N ≤ n
  · have hlo : (n:ℝ)^2 ≤ x := by nlinarith only [hn, hs, hn0]
    have hhi : x-(n:ℝ)^2 ≤ 3 * √x := by
      nlinarith only [hn, ht, hs, hr]
    calc
      deficit x ≤ deficit ((n:ℝ)^2) + (x-(n:ℝ)^2)*log 2 := by
        unfold deficit
        linarith [average_mono (sq_nonneg _) hlo]
      _ ≤ 7*n + 3*√x := add_le_add (square_deficit hn' (hg n hN))
        ((mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hlo)).trans (by simpa using hhi))
      _ ≤ _ := by nlinarith [show (0:ℝ) ≤ N by positivity]
  · have hsmall : √x ≤ N := ht.le.trans (by exact_mod_cast Nat.lt_of_not_ge hN)
    unfold deficit
    have hlx := mul_le_mul_of_nonneg_left hl hx0
    nlinarith [average_nonneg x, mul_le_mul_of_nonneg_right hsmall (sqrt_nonneg x)]

end LCM

