import LCM.Boxes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Switch from averaging over denominators in [1,2] to an integral
of the prime error on a dyadic interval.
-/
noncomputable section
namespace LCM
open Chebyshev Real MeasureTheory Questions

open intervalIntegral

theorem profile_error {x : ℝ} (hx : 0 < x) :
    (∫ u in (1:ℝ)..2, (psi (x/u) - x/u)) = - deficit x := by
  have hint : IntervalIntegrable (fun u : ℝ => x/u) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact continuousOn_const.div continuousOn_id (fun _ hu => (zero_lt_one.trans_le hu.1).ne')
  rw [integral_sub (integrable_profile hx.le) hint]
  simp_rw [div_eq_mul_inv x]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by norm_num), div_one]
  unfold deficit average
  simp_rw [div_eq_mul_inv]
  ring

theorem deficit_integral {x : ℝ} (hx : 0 < x) :
    deficit x = -x * ∫ t in x/2..x, (psi t - t) / t^2 := by
  let g (u : ℝ) := psi (x/u) - x/u
  have ha : x/2 ≤ x := by linarith
  have hf : ContinuousOn (fun t : ℝ => x/t) (Set.uIcc (x/2) x) := by
    rw [Set.uIcc_of_le ha]
    exact continuousOn_const.div continuousOn_id
      (fun _ ht => (lt_of_lt_of_le (by positivity : 0 < x/2) ht.1).ne')
  have hd : ∀ t ∈ Set.Ioo (min (x/2) x) (max (x/2) x),
      HasDerivAt (fun z : ℝ => x/z) (-x/t^2) t := by
    rw [min_eq_left ha, max_eq_right ha]
    intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    simpa using! (hasDerivAt_const t x).div (hasDerivAt_id' t) ht'.ne'
  have eq := integral_comp_mul_deriv_of_deriv_nonpos (g := g) hf hd
    (fun t _ => div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t))
  have ee : x/(x/2) = 2 := by field_simp
  rw [div_self hx.ne', ee, integral_symm 1 2] at eq
  have hmain : (∫ u in (1:ℝ)..2, g u) = -deficit x := profile_error hx
  rw [hmain, neg_neg] at eq
  rw [← eq, ← intervalIntegral.integral_const_mul]
  apply integral_congr
  rw [Set.uIcc_of_le ha]
  intro t ht
  have he : x/(x/t) = t := by rw [div_div_eq_mul_div]; field_simp
  simp only [Function.comp_apply, g, he]
  ring

end LCM

