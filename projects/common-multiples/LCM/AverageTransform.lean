import LCM.PsiTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
The transform of the mean is an integral of transforms. Fubini is
justified by 7 x^(-σ) on [1,∞) × [1,2], with σ > 1.
-/
noncomputable section
namespace LCM
open Chebyshev MeasureTheory Set ArithmeticFunction Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt Topology

def line (s : ℂ) (x u : ℝ) : ℂ :=
  (psi (x/u) : ℂ) * (x:ℂ)^(-s-1)

theorem line_norm (s : ℂ) {x u : ℝ} (hx : 0 < x) (hu : 1 ≤ u) :
    ‖line s x u‖ ≤ 7 * x^(-s.re) := by
  have hp := (psi_mono (div_le_self hx.le hu)).trans (psi_seven hx.le)
  unfold line
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (psi_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.neg_re, Complex.one_re,
    Real.rpow_sub_one hx.ne']
  calc
    _ ≤ 7*x * (x^(-s.re)/x) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by field_simp

theorem line_integrable {s : ℂ} (hs : 1 < s.re) :
    Integrable (Function.uncurry (line s))
      ((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict (Ioc (1:ℝ) 2))) := by
  have hpow : IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1)) (Ioi (1:ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  have hb : IntegrableOn (fun x : ℝ => x^(-s.re)) (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine ((hb.comp_fst (volume.restrict (Ioc (1:ℝ) 2))).const_mul (7:ℝ)).mono' ?_ ?_
  · exact (psi_mono.measurable.comp (measurable_fst.div measurable_snd)).complex_ofReal
      |>.aestronglyMeasurable.mul
        (hpow.comp_fst (volume.restrict (Ioc (1:ℝ) 2))).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    exact line_norm s (zero_lt_one.trans hp.1) hp.2.1.le

theorem line_mean (s : ℂ) (x : ℝ) :
    (∫ u in Ioc (1:ℝ) 2, line s x u) = (average x : ℂ) * (x:ℂ)^(-s-1) := by
  unfold line average
  rw [integral_mul_const, integral_complex_ofReal, intervalIntegral.integral_of_le (by norm_num)]

theorem average_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (average x : ℂ) * (x:ℂ)^(-s-1)) (Ioi (1:ℝ)) := by
  have h := (line_integrable hs).integral_prod_left
  simp only [Function.uncurry_apply_pair, line_mean] at h
  exact h

theorem power_interval {s : ℂ} (hs : 1 < s.re) :
    (∫ u in Ioc (1:ℝ) 2, (u:ℂ)^(-s)) = ((2:ℂ)^(1-s) - 1) / (1-s) := by
  have hn : -s ≠ -1 := by
    intro eq
    have he := neg_injective eq
    rw [he] at hs
    simp at hs
  rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), integral_cpow]
  · simp [show -s + 1 = 1 - s by ring]
  · exact Or.inr ⟨hn, by rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]; norm_num⟩

theorem average_transform {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ioi (1:ℝ), (average x : ℂ) * (x:ℂ)^(-s-1)) =
      (((2:ℂ)^(1-s) - 1)/(1-s)) * (-logDeriv riemannZeta s / s) := by
  have h := integral_integral_swap (f := line s) (line_integrable hs)
  simp_rw [line_mean] at h
  rw [h, ← power_interval hs, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  exact profile_transform hs hu.1.le

end LCM

