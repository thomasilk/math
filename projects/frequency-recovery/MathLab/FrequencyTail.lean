import MathLab.FrequencyDetect
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
A short interval in time bounds the high frequency mass. Only integrate
finite partial sums of nonnegative terms. This avoids any interchange
of the integral with an infinite series.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

open MeasureTheory
variable {c f : ℕ → ℝ} {D h : ℝ}

theorem integrate_cos (z : ℝ) :
    (∫ x in (0 : ℝ)..1, cos (z * x)) = sinc z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [intervalIntegral.integral_comp_mul_left cos hz, integral_cos,
    smul_eq_mul, mul_one, mul_zero, sin_zero, sub_zero, sinc_of_ne_zero hz]
  ring

theorem integrate_loss (z c : ℕ → ℝ) (i : ℕ) :
    loss c z i = ∫ x in (0 : ℝ)..1, 2 * c i * (1 - cos (z i * x)) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => cos (z i * x)) by fun_prop).intervalIntegrable _ _),
    integrate_cos, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  rfl

theorem time_difference (hc : Summable c) (hp : ∀ i, 0 ≤ c i) (f : ℕ → ℝ) (h t : ℝ) :
    (∑' i, 2 * c i * (1 - cos ((2 * π * (f i * h)) * t))) =
      2 * ((∑' i, c i) - (positive_sum c f (h*t)).re) := by
  let g (i : ℕ) : ℂ := (c i : ℂ) * turn (f i * (h*t))
  have hg : Summable g := hc.of_norm_bounded (fun i => by
    simp only [g, norm_mul, turn_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hp i), le_refl])
  have hr : Summable (fun i => (g i).re) := Complex.reCLM.summable hg
  rw [positive_sum, Complex.re_tsum hg, ← hc.tsum_sub hr, ← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, turn]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  ring_nf

theorem bound_loss (hc : Summable c) (hp : ∀ i, 0 ≤ c i)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∑' i, c i) - (positive_sum c f (h*t)).re ≤ D) :
    (∑' i, loss c (fun j => 2 * π * (f j * h)) i) ≤ 2 * D := by
  let z (j : ℕ) := 2 * π * (f j * h)
  let G (i : ℕ) (x : ℝ) := 2 * c i * (1 - cos (z i * x))
  have hi (i : ℕ) : Continuous (G i) := by unfold G; fun_prop
  apply (loss_sum _ hc hp).tsum_le_of_sum_le
  intro s
  have he (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∑ i ∈ s, G i t ≤ 2 * D := by
    have hg : Summable (fun i => G i t) := by
      refine Summable.of_nonneg_of_le ?_ ?_ (hc.mul_left 4)
      · intro i
        exact mul_nonneg (mul_nonneg zero_le_two (hp i)) (sub_nonneg.mpr (cos_le_one _))
      · intro i
        unfold G
        nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos (z i * t)) (hp i)]
    have hk := hg.sum_le_tsum s (fun i _ =>
      mul_nonneg (mul_nonneg zero_le_two (hp i)) (sub_nonneg.mpr (cos_le_one _)))
    exact hk.trans ((time_difference hc hp f h t).le.trans
      (mul_le_mul_of_nonneg_left (hb t ht) zero_le_two))
  calc
    _ = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, G i t :=
      Finset.sum_congr rfl (fun i _ => integrate_loss z c i)
    _ = ∫ t in (0 : ℝ)..1, ∑ i ∈ s, G i t :=
      (intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable _ _)).symm
    _ ≤ ∫ _t in (0 : ℝ)..1, 2 * D := intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const he
    _ = _ := by simp

end MathLab.Frequencies
