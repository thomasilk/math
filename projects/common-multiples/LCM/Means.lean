import LCM.Weights
import LCM.Substitution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Robin1984.NicolasLandau.WeightedPsiError

/-!
The second mean value theorem expresses a dyadic integral as the
difference between two values of the same weighted tail.
-/
noncomputable section
namespace LCM
open Chebyshev Real MeasureTheory Questions

open Robin1984 intervalIntegral

abbrev tail (t : ℝ) := robinPsiWeightedErrorIntegral 2 t

theorem tail_bounds (hRH : RiemannHypothesis) {t : ℝ} (ht : 2 ≤ t) (hl : 7 ≤ log t) :
    - size t - correction t ≤ tail t ∧ tail t ≤ size t := by
  let z := ∑' p : RiemannXiDivisorZeroIndex,
      robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p
  have hz : |z.re| ≤ size t := (Complex.abs_re_le_norm _).trans (upper_mass hRH ht hl)
  have he := congrArg Complex.re
    (robinPsiWeightedErrorIntegral_eq_zero_sum_correction hRH (by norm_num : 2 ≤ (2:ℕ)) ht)
  change tail t = -z.re - robinTrivialZeroCorrection 2 t at he
  have hc := (robinTrivialZeroCorrection_bounds (by norm_num : 1 ≤ (2:ℕ)) ht).1
  constructor <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2, upper_correction ht]

theorem weighted_integral {b : ℝ} (hb : 1 < b/2) :
    ∃ c ∈ Set.Icc (b/2) b,
      (∫ t in b/2..b, (psi t - t) / t^2) = multiplier b * (tail c - tail b) := by
  let f (t : ℝ) := (psi t - t) * robinRealWeight 2 t
  have hab : b/2 ≤ b := by linarith
  have hint : IntervalIntegrable f volume (b/2) b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrableOn_robinPsiWeightedError (by norm_num : 2 ≤ (2:ℕ)) hb).mono_set
      Set.Ioc_subset_Ioi_self
  obtain ⟨c, hc, heq⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
      hab (multiplier_nonneg hb.le) (multiplier_increasing hb.le) hint
  have hs : tail c - tail b = ∫ t in c..b, f t :=
    integral_Ioi_sub_Ioi (integrableOn_robinPsiWeightedError
      (by norm_num : 2 ≤ (2:ℕ)) (hb.trans_le hc.1)) hc.2
  refine ⟨c, hc, ?_⟩
  rw [hs, ← heq]
  apply integral_congr
  rw [Set.uIcc_of_le hab]
  intro t ht
  exact (change_weight (hb.trans_le ht.1) _).symm

theorem square_mean (hRH : RiemannHypothesis) {n : ℝ} (hn : 64 ≤ n) :
    ∃ c ∈ Set.Icc (n^2/2) (n^2),
      deficit (n^2) ≤ n^2 * (multiplier (n^2) * size c +
        multiplier (n^2) * size (n^2) + multiplier (n^2) * correction c) := by
  have ha : 2 ≤ n^2/2 := by nlinarith
  obtain ⟨c, hc, h⟩ := weighted_integral (b := n^2) (by linarith)
  have h2 := ha.trans hc.1
  have h3 := h2.trans hc.2
  have hl := log_div_sq hn
  have hl2 := hl.trans (log_le_log (by linarith) hc.1)
  have hl3 := hl2.trans (log_le_log (by linarith) hc.2)
  have hdiff : tail (n^2) - tail c ≤ size c + size (n^2) + correction c := by
    linarith [(tail_bounds hRH h2 hl2).1, (tail_bounds hRH h3 hl3).2]
  refine ⟨c, hc, ?_⟩
  rw [deficit_integral (by nlinarith), h]
  have hmul := mul_le_mul_of_nonneg_left hdiff (multiplier_nonneg (by linarith : 1 ≤ n^2))
  linarith only [mul_le_mul_of_nonneg_left hmul (sq_nonneg n)]

end LCM

