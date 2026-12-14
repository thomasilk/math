import LCM.Scale
import Robin1984.NicolasLandau.RobinWeightedIntegral
import Robin1984.NicolasLandau.ZeroConstantBound

/-!
Bound the two terms in Robin's estimate separately. Preserve the
stronger upper bound, since only one endpoint pays the correction.
-/
noncomputable section
namespace LCM
open Chebyshev Real MeasureTheory Questions

open Robin1984

theorem change_weight {t : ℝ} (ht : 1 < t) (u : ℝ) :
    multiplier t * (u * robinRealWeight 2 t) = u / t^2 := by
  have ht0 : 0 < t := by linarith
  have hl := Real.log_pos ht
  have h2 : (2:ℝ) * log t + 1 ≠ 0 := by positivity
  unfold multiplier robinRealWeight
  rw [show -(↑(2:ℕ) : ℝ) - 1 = -↑(3:ℕ) by norm_num,
    Real.rpow_neg ht0.le, Real.rpow_natCast]
  push_cast
  field_simp

theorem scale_power {t : ℝ} (ht : 0 < t) :
    t ^ ((1/2:ℝ) - (↑(2:ℕ) : ℝ)) = (t * √t)⁻¹ := by
  rw [show (1/2:ℝ) - (↑(2:ℕ) : ℝ) = -(1 + 1/2) by norm_num,
    Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]

def size (t : ℝ) : ℝ := 11/100 * (t * √t)⁻¹ * (log t)⁻¹

def correction (t : ℝ) : ℝ := 2 * (t^2)⁻¹ * (log t)⁻¹

theorem upper_mass (hRH : RiemannHypothesis) {t : ℝ} (ht : 2 ≤ t) (hl : 7 ≤ log t) :
    ‖∑' p : RiemannXiDivisorZeroIndex,
      robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p‖ ≤
      size t := by
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < log t := by linarith
  refine (norm_tsum_robinZeroKernel_div_rho_le_paper hRH (by norm_num : 1 ≤ (2:ℕ)) ht1).trans ?_
  rw [scale_power ht0]
  have h1 := robin_zero_constant_le_one_twentieth
  have h2 := log_part_le hl
  change _ * (_ * _ * ((↑(2:ℕ):ℝ) + _ + 4 *
    ((((2*2-1:ℕ):ℝ)) * log t^2)⁻¹)) ≤ size t
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceSub]
  unfold size
  calc
    _ ≤ 1/20 * ((t * √t)⁻¹ * (log t)⁻¹ *
        ((2:ℝ) + (log t)⁻¹ + 4 * (3 * log t^2)⁻¹)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ 1/20 * ((t * √t)⁻¹ * (log t)⁻¹ * (11/5)) := by gcongr
    _ = _ := by ring

theorem upper_correction {t : ℝ} (ht : 2 ≤ t) :
    robinTrivialZeroCorrection 2 t ≤ correction t := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < log t := log_pos (by linarith)
  refine (robinTrivialZeroCorrection_bounds (by norm_num : 1 ≤ (2:ℕ)) ht).2.trans ?_
  rw [Real.rpow_neg ht0.le, Real.rpow_natCast]
  unfold correction
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right log_two_pi_le (by positivity)) (by positivity)

theorem weighted_size {b t : ℝ} (hb : 0 < b) (hbl : 7 ≤ log (b/2)) (ht : b/2 ≤ t) :
    multiplier b * size t ≤ 121/2000 * (b / (t * √t)) := by
  have ht0 : 0 < t := by linarith
  unfold size
  calc
    _ = 11/100 * (t * √t)⁻¹ * (multiplier b * (log t)⁻¹) := by ring
    _ ≤ 11/100 * (t * √t)⁻¹ * (11/20 * b) :=
      mul_le_mul_of_nonneg_left (multiplier_le hb hbl ht) (by positivity)
    _ = _ := by rw [div_eq_mul_inv b]; ring

theorem weighted_correction {b t : ℝ} (hb : 0 < b) (hbl : 7 ≤ log (b/2)) (ht : b/2 ≤ t) :
    multiplier b * correction t ≤ 22/5 / b := by
  have ht0 : 0 < t := by linarith
  unfold correction
  calc
    _ = 2 * (t^2)⁻¹ * (multiplier b * (log t)⁻¹) := by ring
    _ ≤ 2 * (t^2)⁻¹ * (11/20 * b) :=
      mul_le_mul_of_nonneg_left (multiplier_le hb hbl ht) (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith [pow_le_pow_left₀ (by positivity) ht 2]

end LCM

