import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Rounding the sample budget down costs nothing when the
logarithmic factor is at least two and the sampling ratio is at most two. -/
noncomputable section
namespace MathLab.Fill
open Real

theorem log_survival {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    2*p/(2-p) ≤ -log (1-p) := by
  have hn := sub_pos.mpr hp'
  have he := le_log_one_add_of_nonneg (div_nonneg hp.le hn.le)
  rw [show 1+p/(1-p) = (1-p)⁻¹ by field_simp; ring, log_inv] at he
  refine le_trans ?_ he
  apply le_of_eq
  have h₂ : 0 < 2-p := by linarith
  field_simp
  ring

theorem floor_budget {p A : ℝ} (hp : 0 < p) (hp' : p ≤ 2) (ha : 0 < A)
    (hL : 2 ≤ log A) :
    ∃ t : ℕ, t * p ≤ log A ∧ (1 - min 1 p) ^ t ≤ A⁻¹ := by
  let t := ⌊log A / p⌋₊
  have ht : 1 ≤ t := (Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hp, one_mul]; linarith))
  have hl : (t:ℝ) * p ≤ log A :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by exact div_nonneg (by linarith) hp.le))
  have hr : log A < ((t:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  refine ⟨t, hl, ?_⟩
  rcases le_or_gt 1 p with he|he
  · rw [min_eq_left he, sub_self, zero_pow (Nat.ne_of_gt ht)]
    exact inv_nonneg.mpr ha.le
  rw [min_eq_right he.le, ← log_le_log_iff (pow_pos (sub_pos.mpr he) _) (inv_pos.mpr ha),
    log_pow, log_inv]
  have hx : log A ≤ t * (2*p/(2-p)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 2-p)]
    nlinarith only [hr, mul_le_mul_of_nonneg_right hL hp.le]
  linarith only [hx.trans
    (mul_le_mul_of_nonneg_left (log_survival hp he) (Nat.cast_nonneg t))]

theorem log_threshold {b : ℝ} (hb : 2 ≤ b) : 2 ≤ log (1+2*b^2) := by
  have h : (8:ℝ) ≤ 1 + 2*b^2 := by nlinarith
  refine le_trans ?_ (log_le_log (by norm_num) h)
  rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
  have hx := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
  norm_num at hx ⊢
  linarith

end MathLab.Fill

