import LCM.Rate

/-!
The half-exponent specializes the analytic swing estimates to
integer inequalities. All logarithms disappear from the statement.
-/
noncomputable section
namespace LCM
open Questions Real

theorem upper_swing (n k : ℕ) :
    2 ^ (n^3 + k*n^2) < product n ↔ (k:ℝ) * log 2 * n^2 < excess n := by
  have hp : (0:ℝ) < product n := by exact_mod_cast product_pos n
  have he : 2 ^ (n^3+k*n^2) < product n ↔
      (2:ℝ) ^ (n^3+k*n^2) < (↑(product n):ℝ) := by norm_cast
  rw [he, ← log_lt_log_iff (by positivity) hp, log_pow]
  unfold excess
  push_cast
  constructor <;> intro h <;> linarith

theorem lower_swing (n k : ℕ) :
    product n * 2 ^ (k*n^2) < 2 ^ (n^3) ↔ excess n < -((k:ℝ) * log 2 * n^2) := by
  have hp : (0:ℝ) < product n := by exact_mod_cast product_pos n
  have he : product n * 2 ^ (k*n^2) < 2 ^ (n^3) ↔
      (↑(product n):ℝ) * 2 ^ (k*n^2) < (2:ℝ) ^ (n^3) := by norm_cast
  rw [he, ← log_lt_log_iff (by positivity) (by positivity), log_mul hp.ne' (by positivity),
    log_pow, log_pow]
  unfold excess
  push_cast
  constructor <;> intro h <;> linarith

theorem quadratic (A : ℝ) (n : ℕ) : A * ((n:ℝ)^2)^(1/2:ℝ) * n = A * n^2 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _), pow_two, mul_assoc]

theorem swings : Questions.Swings := by
  constructor
  · intro hn k N
    have hex : ∃ s : ℂ, 1/2 < s.re ∧ riemannZeta s = 0 := by
      by_contra! h
      exact hn (reflect_right h)
    obtain ⟨s, hs, hz⟩ := hex
    have hA : 0 ≤ (k:ℝ) * log 2 := by positivity
    obtain ⟨m, n, hm, hn, hl, hu⟩ := oscillate hz le_rfl hs hA N
    rw [quadratic] at hl hu
    exact ⟨m, n, hm, hn, (upper_swing m k).2 hl, (lower_swing n k).2 hu⟩
  · intro h hRH
    obtain ⟨_, n, _, hn, _, hu⟩ := h 0 4
    have ht : product n < 2 ^ (n^3) := by simpa using hu
    exact (not_lt_of_ge ht.le) (forward hRH n hn)

end LCM

