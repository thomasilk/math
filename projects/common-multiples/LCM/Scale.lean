import LCM.Endpoint

/-!
Comparison between the dyadic integral and the tail used in Robin's
second lemma with index 2. Only real inequalities are needed here.
-/
noncomputable section
namespace LCM
open Chebyshev Real MeasureTheory Questions

/-- Multiplier that turns Robin's n=2 weight into t^(-2). -/
def multiplier (t : ℝ) := t * (log t)^2 / (2 * log t + 1)

theorem multiplier_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ multiplier t := by
  have hp := Real.log_nonneg ht
  have : 0 ≤ t := by linarith
  unfold multiplier
  positivity

theorem multiplier_increasing {a b : ℝ} (ha : 1 ≤ a) :
    MonotoneOn multiplier (Set.Icc a b) := by
  intro u hu v _ huv
  have hu' := ha.trans hu.1
  have h1 := Real.log_nonneg hu'
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans_le huv
  have h2 := Real.log_le_log hu0 huv
  have h3 := h1.trans h2
  have hmul : log u ^ 2 / (2 * log u + 1) ≤ log v ^ 2 / (2 * log v + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg h1 h3) (sub_nonneg.mpr h2),
      pow_le_pow_left₀ h1 h2 2]
  unfold multiplier
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul huv hmul (by positivity) hv0.le

theorem multiplier_le {b t : ℝ} (hb : 0 < b) (hbl : 7 ≤ log (b/2)) (ht : b/2 ≤ t) :
    multiplier b * (log t)⁻¹ ≤ 11/20 * b := by
  have hhalf : b/2 ≤ b := by linarith
  have hbl' := hbl.trans (Real.log_le_log (by positivity) hhalf)
  have hlt := hbl.trans (Real.log_le_log (by positivity) ht)
  have hb' : 0 < log b := by linarith
  have ht' : 0 < log t := by linarith
  have hratio := (log_ratio hb hbl).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ht) (by norm_num))
  calc
    _ ≤ (b * log b / 2) * (log t)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold multiplier
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_pos hb hb']
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_iff₀ ht']
      nlinarith only [mul_le_mul_of_nonneg_left hratio hb.le]

theorem log_part_le {t : ℝ} (ht : 7 ≤ log t) :
    (2:ℝ) + (log t)⁻¹ + 4 * (3 * (log t)^2)⁻¹ ≤ 11/5 := by
  have hsq : 147 ≤ 3 * log t^2 := by nlinarith
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 7) ht
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 147) hsq
  simp only [one_div] at h1 h2
  linarith

theorem lower_scale {n t : ℝ} (hn : 0 < n) (ht : n^2/2 ≤ t) :
    n^2 / (t * √t) ≤ 3/n := by
  have ht0 : 0 < t := by nlinarith
  have hs : 2/3*n ≤ √t := by
    nlinarith [Real.sq_sqrt ht0.le, Real.sqrt_nonneg t, sq_nonneg n]
  rw [div_le_div_iff₀ (by positivity) hn]
  nlinarith only [mul_le_mul ht hs (by positivity) ht0.le]

theorem upper_scale {n : ℝ} (hn : 0 < n) :
    n^2 / (n^2 * √(n^2)) = 1/n := by
  rw [Real.sqrt_sq hn.le]
  field_simp

end LCM

