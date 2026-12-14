import LCM.Chebyshev
import LCM.Forward

/-!
For n ≥ 5 the quadratic excess is greater than one sixth in base two.
The exceptional n = 4 still passes the original test, but with a
strictly smaller excess. All order comparisons can be written on ℕ.
-/
noncomputable section
namespace LCM
open Questions Real

def excess (n : ℕ) := log (product n) - (n:ℝ)^3 * log 2

theorem separation_iff (n : ℕ) : 2^(6*n^3+n^2) < product n ^ 6 ↔
    log 2 * (n:ℝ)^2 / 6 < excess n := by
  have hp : (0:ℝ) < product n := by exact_mod_cast product_pos n
  have he : 2^(6*n^3+n^2) < product n ^ 6 ↔
      (2:ℝ)^(6*n^3+n^2) < (↑(product n):ℝ)^6 := by norm_cast
  rw [he, ← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  unfold excess
  constructor <;> intro h <;> linarith

theorem minimum_iff (n : ℕ) :
    product 4 ^ (n^2) * 2 ^ (16*n^3) < product n ^ 16 * 2 ^ (64*n^2) ↔
    excess 4 * (n:ℝ)^2 < excess n * 16 := by
  have hp : (0:ℝ) < product n := by exact_mod_cast product_pos n
  have h4 : (0:ℝ) < product 4 := by exact_mod_cast product_pos 4
  have he : product 4 ^ (n^2) * 2 ^ (16*n^3) < product n ^ 16 * 2 ^ (64*n^2) ↔
      (↑(product 4):ℝ) ^ (n^2) * 2 ^ (16*n^3) <
      (↑(product n):ℝ) ^ 16 * 2 ^ (64*n^2) := by norm_cast
  rw [he, ← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow]
  unfold excess
  push_cast
  constructor <;> intro h <;> linarith

theorem fourth : 0 < excess 4 ∧ excess 4 < log 2 * 16 / 6 := by
  have hp : (0:ℝ) < product 4 := by exact_mod_cast product_pos 4
  have hs : product 4 ^ 6 < 2 ^ (6*4^3 + 4^2) := by rw [product_eq]; decide +kernel
  have ht : (↑(product 4):ℝ) ^ 6 < 2 ^ (6*4^3 + 4^2 : ℕ) := by exact_mod_cast hs
  rw [← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow] at ht
  unfold excess
  constructor
  · exact sub_pos.mpr ((greater_iff 4).mp (small 4 (by norm_num) (by norm_num)))
  · push_cast at ht ⊢
    linarith

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem finite_margin {n : ℕ} (hn : 5 ≤ n) (hu : n < 64) :
    2 ^ (6*n^3+n^2) < product n ^ 6 := by
  rw [product_eq]
  interval_cases n <;> decide +kernel

theorem margin (hRH : RiemannHypothesis) {n : ℕ} (hn : 5 ≤ n) :
    log 2 * (n:ℝ)^2 / 6 < excess n := by
  rcases lt_or_ge n 64 with hu|hu
  · exact (separation_iff n).1 (finite_margin hn hu)
  have he : 64 ≤ (n:ℝ) := by exact_mod_cast hu
  have hs := strong_endpoint he
  have hd := square_bound hRH he
  have hb := (boxes (n := n) (by omega)).1
  unfold deficit at hd
  unfold excess
  nlinarith only [hs, hb, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end LCM

