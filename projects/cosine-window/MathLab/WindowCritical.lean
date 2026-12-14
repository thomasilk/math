import MathLab.WindowTransition

/-!
Right at the transition k = π, signed profiles have a one-dimensional
family of minimizers at fixed total mass. Pin the cumulative mass at the
midpoint and the remaining spectral gap is 3/4.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real
variable {f : ℝ → ℝ} {w : ℝ}

theorem pi_sin : sin (π*hi) ≠ 0 := by
  rw [hi, ← div_eq_mul_one_div, sin_pi_div_two]
  norm_num

theorem pi_min (hw : π^2 = 2*w^2) : minimumCost w π = π^2/4 := by
  rw [minimumCost, bend, hi, ← div_eq_mul_one_div, cos_pi_div_two]
  ring_nf
  linarith

theorem critical_wave (hw : π^2 = 2*w^2) (m t : ℝ) :
    cost w (wave π m π t) = π^2*m^2/4 := by
  rw [cost_wave hw pi_sin sin_pi pi_ne_zero, pi_min hw, div_self (pow_ne_zero _ pi_ne_zero)]
  ring

def bias (f : ℝ → ℝ) := prim f lo 0 - mass f / 2

def criticalTarget (f : ℝ → ℝ) := wave π (mass f) π (bias f)

theorem critical_stability (hf : Continuous f) (hw : π^2 = 2*w^2) :
    π^2*(mass f)^2/4 + 3/4 * (∫ x in lo..hi, (f x - criticalTarget f x)^2) ≤ cost w f := by
  let A := arc π lo (bias f)
  let g := speed π lo (bias f)
  have hl : A lo = 0 := arc_zero _ _ _
  have hr : A hi = 0 := by simp [A, arc, unit_length]
  have hm : (errorPath π f - A) ((lo+hi)/2) = 0 := by
    have hc : A 0 = bias f := by
      unfold A arc
      rw [show π*(0-lo) = π/2 by unfold lo; ring, sin_pi_div_two, mul_one]
    rw [show (lo+hi)/2 = 0 by norm_num [lo, hi], Pi.sub_apply, hc]
    simp [errorPath, centered, ideal, bias]
  have hs : ∀ x, HasDerivAt A (g x) x := arc_has _ _ _
  have ht : ∀ x, HasDerivAt g (-(π^2)*A x) x := speed_has _ _ _
  have hD : Continuous (errorRate π f - g) := (error_cont hf π).sub (speed_cont _ _ _)
  have hd : ∀ x, HasDerivAt (errorPath π f - A) ((errorRate π f - g) x) x :=
    fun x => (error_has hf π x).sub (hs x)
  have he := center_bound π lo_lt_hi (by simp [hl, error_lo pi_sin])
    (by simp [hr, error_hi pi_sin]) hm hd hD
  have hp : gapFactor π ((hi-lo)/2) = 3/4 := by
    rw [unit_length, gapFactor]
    have hn := pi_ne_zero
    field_simp
    ring
  have hg : errorRate π f - g = fun x => f x - criticalTarget f x := by
    ext x
    simp only [errorRate, Pi.sub_apply, criticalTarget, wave, Pi.add_apply, g, sub_add_eq_sub_sub]
  rw [cost_exact hf hw pi_sin, pi_min hw,
    action_split (error_has hf π) (error_cont hf π) hs ht
      ((error_lo pi_sin f).trans hl.symm) ((error_hi pi_sin f).trans hr.symm),
    hr, hl, mul_zero, mul_zero, sub_zero, zero_add]
  rw [hp, hg] at he
  rw [show π^2*(mass f)^2/4 = π^2/4 * (mass f)^2 by ring, hg]
  exact add_le_add_right he _

theorem critical_lower (hf : Continuous f) (hw : π^2 = 2*w^2) :
    π^2*(mass f)^2/4 ≤ cost w f := by
  have hn := intervalIntegral.integral_nonneg (μ := volume) lo_lt_hi.le
    (f := fun x => (f x - criticalTarget f x)^2) fun _ _ => sq_nonneg _
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hn))
    (critical_stability hf hw)

theorem critical_equality (hf : Continuous f) (hw : π^2 = 2*w^2) :
    cost w f = π^2*(mass f)^2/4 ↔
      ∃ t, EqOn f (wave π (mass f) π t) (Icc lo hi) := by
  constructor
  · intro he
    have hs := critical_stability hf hw
    refine ⟨bias f, ?_⟩
    intro x hx
    by_contra hne
    have hc : Continuous (criticalTarget f) := wave_cont _ _ _ _
    have ht : Continuous (fun x => (f x - criticalTarget f x)^2) := by fun_prop
    have hp := intervalIntegral.integral_pos lo_lt_hi ht.continuousOn
      (fun _ _ => sq_nonneg _) ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
    linarith
  · rintro ⟨t, ht⟩
    rw [cost_congr w ht, critical_wave hw]

end MathLab.Window

