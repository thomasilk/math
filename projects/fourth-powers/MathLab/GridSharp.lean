import MathLab.GridCell

/-!
Sharpness is witnessed by a single discrete measure. For each constant C
strictly below two, the estimate with C fails at arbitrarily large arguments,
even though every fourth-power sample is zero. This statement concerns the
full class of nonnegative weights. It asserts no sharpness for primes.
-/
noncomputable section
namespace MathLab.Grid.Example
open Real

/-- Exact deviation at the geometric midpoint between two sampled scales. -/
theorem geometric_value {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    secant (a ^ 4) (b ^ 4) * (1 / a ^ 4 - 1 / (a * b) ^ 2) +
      (log (a ^ 4) - log ((a * b) ^ 2)) =
      2 * log (b / a) * ((b ^ 2 - a ^ 2) / (b ^ 2 + a ^ 2)) := by
  have hb := ha.trans hab
  have hp : 0 < b ^ 4 - a ^ 4 := sub_pos.mpr (by gcongr)
  have hh : 0 < 1 / a ^ 4 - 1 / b ^ 4 := sub_pos.mpr
    (one_div_lt_one_div_of_lt (by positivity) (by gcongr))
  rw [secant, log_pow, log_pow, log_pow, log_mul ha.ne' hb.ne', log_div hb.ne' ha.ne']
  push_cast
  field_simp [hp.ne', hh.ne']
  ring

/-- A lower bound in the same units as the upper interpolation bound. -/
theorem geometric_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    4 * a * b / (a ^ 2 + b ^ 2) * (b - a) ^ 2 ≤
      a * b * (2 * log (b / a) * ((b ^ 2 - a ^ 2) / (b ^ 2 + a ^ 2))) := by
  have hb := ha.trans hab
  have h := le_log_one_add_of_nonneg (show 0 ≤ b / a - 1 from
    sub_nonneg.mpr ((one_le_div ha).mpr hab.le))
  rw [add_sub_cancel] at h
  have h' : 0 < b / a - 1 + 2 := by linarith [show 0 < b / a by positivity]
  rw [show 2 * (b / a - 1) / (b / a - 1 + 2) = 2 * (b - a) / (b + a) by
        rw [div_eq_div_iff h'.ne' (add_pos hb ha).ne']; field_simp; ring] at h
  have h'' : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (by gcongr)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      (div_nonneg h'' (by positivity))) (mul_pos ha hb).le)
  field_simp
  ring

theorem peak {n : ℕ} (hn : 0 < n) :
    2 - 2 / ((n : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2) ≤
      √(((n : ℝ) * (n + 1)) ^ 2) * residual (((n : ℝ) * (n + 1)) ^ 2) := by
  have ha : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hab : (n : ℝ) < n + 1 := by linarith
  have hl : (n : ℝ) ^ 4 ≤ ((n : ℝ) * (n + 1)) ^ 2 := by
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) * n) ^ 2 by ring]
    gcongr
  have hr : ((n : ℝ) * (n + 1)) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by
    rw [show ((n : ℝ) + 1) ^ 4 = (((n : ℝ) + 1) * (n + 1)) ^ 2 by ring]
    gcongr
  rw [sqrt_sq (by positivity), inside hn hl hr, slope, ite_eq_right (Nat.ne_of_gt hn),
    geometric_value ha hab]
  refine le_trans (le_of_eq ?_) (geometric_lower ha hab)
  field_simp
  ring

/-- No smaller constant works, even eventually and for one fixed measure. -/
theorem sharp :
    ∃ R : ℝ → ℝ, Weighted R 1 ∧ (∀ n : ℕ, 1 ≤ n → R ((n : ℝ) ^ 4) = 0) ∧
      ∀ C : ℝ, C < 2 → ∀ X : ℝ, ∃ z, X < z ∧ C < √z * R z := by
  refine ⟨residual, weighted, sample_zero, fun C hC X => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max X (max 1 (2 / (2 - C))))
  obtain ⟨hX, h⟩ := max_lt_iff.mp hn
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp h
  have hn' : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hbig : (n : ℝ) < n ^ 2 + ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hl : 2 / ((n : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2) < 2 - C := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ (by linarith : 0 < 2 - C)).mp (hn₂.trans hbig)
  refine ⟨_, ?_, lt_of_lt_of_le (by linarith only [hl]) (peak hn')⟩
  have hmul : (n : ℝ) < (n : ℝ) * (n + 1) := by nlinarith
  nlinarith [hX.trans hmul]

end MathLab.Grid.Example
