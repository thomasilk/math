import MathLab.WindowStability
import Zeta23.ThmD.Functional

/-!
Direct application to the exact functional in the Anthropic repository.
The dependency Functional.lean is built without changes. This connects
our estimate for arbitrary continuous profiles to the upstream evaluation
of the value at a single profile.
-/
noncomputable section
namespace MathLab.Window
open Real Zeta23.ThmD
variable {w : ℝ} {f : ℝ → ℝ}

theorem scale_eq (w : ℝ) : (√2*w)^2 = 2*w^2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

theorem scale_lt_pi (hw : 0 < w) (h1 : w ≤ 1) : √2*w < π := by
  have hh := theta_lt_pi_div_two hw.le h1
  rw [← sqrt2_mul_half] at hh
  linarith

theorem cStar_mul_minimum (hw : 0 < w) (h1 : w ≤ 1) :
    cStar w * minimumCost w (√2*w) = w := by
  have hs := sin_theta_pos hw h1
  have hd : 0 < cos (theta w) + theta w * sin (theta w) := by
    linarith [cStar_denom_ge hw.le h1]
  rw [minimumCost, bend, hi, sqrt2_mul_half, cStar, div_mul_eq_mul_div, div_eq_iff hd.ne']
  field_simp
  rw [← sqrt2_mul_half]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem minimum_pos (hw : 0 < w) (h1 : w ≤ 1) :
    0 < minimumCost w (√2*w) := by
  by_contra! h
  have ht := mul_nonpos_of_nonneg_of_nonpos (cStar_pos hw h1).le h
  rw [cStar_mul_minimum hw h1] at ht
  exact hw.not_ge ht

/-- The upstream functional is maximal at its stated cosine profile.
No assumption of evenness or positivity on the continuous input. -/
theorem cFun_optimal (hf : Continuous f) (hw : 0 < w) (h1 : w ≤ 1) :
    cFun w f ≤ cFun w (vStar w) := by
  rw [cFun_vStar hw h1]
  change w * (mass f)^2 / cost w f ≤ cStar w
  have hc := cStar_pos hw h1
  by_cases hm : mass f = 0
  · simpa [hm] using hc.le
  have hmin := cost_lower hf (scale_eq w) (by positivity) (scale_lt_pi hw h1)
  have he := lt_of_lt_of_le (mul_pos (minimum_pos hw h1) (sq_pos_of_ne_zero hm)) hmin
  apply (div_le_iff₀ he).mpr
  have hz := mul_le_mul_of_nonneg_left hmin hc.le
  rw [← mul_assoc, cStar_mul_minimum hw h1] at hz
  exact hz

/-- A score reaching the maximum forces pointwise agreement, up to scale. -/
theorem cFun_rigid (hf : Continuous f) (hw : 0 < w) (h1 : w ≤ 1)
    (he : cFun w f = cStar w) :
    Set.EqOn f (profile (√2*w) (mass f)) (Set.Icc lo hi) := by
  change w * (mass f)^2 / cost w f = cStar w at he
  have hc := cStar_pos hw h1
  have hn : cost w f ≠ 0 := by
    intro hz
    rw [hz, div_zero] at he
    exact hc.ne he
  apply rigidity hf (scale_eq w) (by positivity) (scale_lt_pi hw h1)
  apply mul_left_cancel₀ hc.ne'
  rw [← (div_eq_iff hn).mp he, ← mul_assoc, cStar_mul_minimum hw h1]

#print axioms cFun_optimal
#print axioms cFun_rigid
#print axioms cost_balanced
#print axioms cost_cut

end MathLab.Window

