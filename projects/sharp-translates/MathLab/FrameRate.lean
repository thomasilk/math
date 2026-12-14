import MathLab.FrameJensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
Scalar estimates for a nearly optimal second moment. The leading
constant of the logarithmic sample budget is one. The error paid for
using only the first two traces is below 3ε of the target dimension.
-/
noncomputable section
namespace MathLab.Fill
open Real

theorem lower_rate {a b L q : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hL : 0 ≤ L) (hq : q ≤ 1) (hm : L * q ≤ a) (hr : L * b ≤ a^2) (t : ℕ) :
    L * (1 - (1 - q) ^ t) ≤ a ^ 2 / b * (1 - (1 - b / a) ^ t) := by
  let w := L*b/a^2
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr ((div_le_one (by positivity : 0 < a^2)).mpr hr)
  have he : w * q ≤ b / a := by
    unfold w
    field_simp
    exact hm
  have hl : 1 - b/a ≤ w*(1-q) + (1-w)*1 := by linarith only [he]
  have hj := (convexOn_pow (𝕜 := ℝ) t).2 (show 1-q ∈ Set.Ici 0 from sub_nonneg.mpr hq)
    (show (1:ℝ) ∈ Set.Ici 0 from (zero_le_one : (0:ℝ) ≤ 1)) hw hw' (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hj hl
  have h := (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one ha).mpr hba)) hl t).trans hj
  have he' : w * (1 - (1 - q)^t) ≤ 1 - (1 - b/a)^t := by linarith only [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ a^2 / b))
  rw [← mul_assoc, show (a^2 / b)*w = L by unfold w; field_simp]

theorem time_bound {D n δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    {t : ℕ} (ht : 0 < t) (h : D * log δ⁻¹ ≤ t * n) :
    (1 - min 1 (n / D)) ^ t ≤ δ := by
  rcases le_total 1 (n / D) with h₁ | h₁
  · rw [min_eq_left h₁, sub_self, zero_pow ht.ne']
    exact hδ.le
  rw [min_eq_right h₁]
  have he : 1 - n / D ≤ exp (-(n/D)) := by linarith only [add_one_le_exp (-(n/D))]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr h₁) he t).trans ?_
  rw [← exp_nat_mul, ← le_log_iff_exp_le hδ]
  rw [log_inv] at h
  field_simp
  linarith only [h]

theorem from_two_bounds {D n ε δ a b : ℝ}
    (hD : 0 < D) (hn : 0 < n)
    (hε : 0 ≤ ε) (hε' : 3 * ε ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hl : (1-ε)*n ≤ a) (hu : D*b ≤ (1+ε)*n^2)
    {t : ℕ} (ht : (1 - min 1 (n / D)) ^ t ≤ δ) :
    (1 - 3*ε)*(1-δ)*D ≤ a^2 / b * (1 - (1 - b / a) ^ t) := by
  let L := (1 - 3*ε)*D
  have h0 := sub_nonneg.mpr hε'
  have hL : 0 ≤ L := mul_nonneg h0 hD.le
  have hm : L * min 1 (n / D) ≤ a := by
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right ..) hL) ?_
    have he : L*(n/D) = (1-3*ε)*n := by unfold L; field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-3*ε ≤ 1-ε) hn.le).trans hl
  have hr : L*b ≤ a^2 := by
    calc
      _ = (1-3*ε)*(D*b) := mul_assoc _ _ _
      _ ≤ (1-3*ε)*((1+ε)*n^2) := mul_le_mul_of_nonneg_left hu h0
      _ ≤ ((1-ε)*n)^2 := by nlinarith only [sq_nonneg (ε*n)]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) hn.le) hl 2
  refine le_trans ?_ (lower_rate ha hb hba hL (min_le_left ..) hm hr t)
  rw [mul_right_comm (1-3*ε) (1-δ)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) hL

end MathLab.Fill
