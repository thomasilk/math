import MathLab.FrameFloor

/-! Explicit constants for the scale b in the spreading argument. -/
noncomputable section
namespace MathLab.Fill
open Real

theorem error_small {b : ℝ} (hb : 2 ≤ b) :
    3 * ((8*b^2)⁻¹ + (b^8)⁻¹) ≤ (2*b^2)⁻¹ := by
  have hp : 0 < b := by linarith
  have h : (2:ℝ)^6 ≤ b^6 := pow_le_pow_left₀ (by norm_num) hb _
  field_simp
  nlinarith only [h]

theorem round_spare {b : ℝ} (hb : 2 ≤ b) :
    3 * (b^8)⁻¹ + (1+2*b^2)⁻¹ ≤ (2*b^2)⁻¹ := by
  have hp : 0 < b := by linarith
  have h : (2:ℝ)^4 ≤ b^4 := pow_le_pow_left₀ (by norm_num) hb _
  have h' : (2:ℝ)^2 ≤ b^2 := pow_le_pow_left₀ (by norm_num) hb _
  have hi := mul_le_mul_of_nonneg_right h (sq_nonneg b)
  field_simp
  nlinarith only [hi, h']

theorem error_bound {b : ℝ} (hb : 2 ≤ b) :
    3 * ((8*b^2)⁻¹ + (b^8)⁻¹) ≤ 1 ∧
    1 - 7/(8*b^2) ≤ (1-3*((8*b^2)⁻¹ + (b^8)⁻¹)) * (1-(1+2*b^2)⁻¹) := by
  have hp : 0 < b := by linarith
  have ht := error_small hb
  have hu : (2*b^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hv := round_spare hb
  refine ⟨ht.trans hu, ?_⟩
  have hi : (2*b^2)⁻¹ + 3*(8*b^2)⁻¹ = 7/(8*b^2) := by field_simp; ring
  have hn : 0 ≤ 3 * ((8*b^2)⁻¹ + (b^8)⁻¹) * (1+2*b^2)⁻¹ := by positivity
  linarith only [ht, hv, hi, hn]

theorem budget {b D n : ℝ} (hb : 2 ≤ b) (hD : 0 < D) (hn : 0 < n)
    (h : (1 - (8*b^2)⁻¹) * n ≤ D) :
    ∃ t : ℕ, t * n ≤ D * log (1+2*b^2) ∧ (1 - min 1 (n / D)) ^ t ≤ (1+2*b^2)⁻¹ := by
  have he : (8*b^2)⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ (by nlinarith) (by norm_num)).2 (by nlinarith)
  have hp : n/D ≤ 2 := (div_le_iff₀ hD).mpr (by nlinarith [mul_le_mul_of_nonneg_right he hn.le])
  obtain ⟨t, h₁, h₂⟩ :=
    floor_budget (div_pos hn hD) hp (by positivity) (log_threshold hb)
  refine ⟨t, ?_, h₂⟩
  rw [← mul_div_assoc, div_le_iff₀ hD, mul_comm (log _)] at h₁
  exact h₁

end MathLab.Fill

