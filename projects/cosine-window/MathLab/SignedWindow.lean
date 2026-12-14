import MathLab.WindowCritical

/-!
Past the transition the sign constraint matters. At any prescribed mass
the costs of signed continuous windows have no lower bound. We compare
the costs of a critical wave at two different frequencies.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real
variable {f : ℝ → ℝ} {w k : ℝ}

theorem first_half_lower (hf : Continuous f) :
    2 * prim f lo 0 - 1/2 ≤ ∫ x in lo..hi, f x ^ 2 := by
  have hc : Continuous (fun x => 2 * f x - 1) := by fun_prop
  have ht : Continuous (fun x => f x ^ 2) := by fun_prop
  have ho : lo ≤ 0 := by norm_num [lo]
  have hi' : 0 ≤ hi := by norm_num [hi]
  have he := intervalIntegral.integral_mono_on (μ := volume) ho (hc.intervalIntegrable _ _)
    (ht.intervalIntegrable _ _) (fun x _ => by nlinarith [sq_nonneg (f x - 1)])
  have hz : Continuous (fun x => 2 * f x) := by fun_prop
  rw [intervalIntegral.integral_sub (hz.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, show 0 - lo = 1/2 by norm_num [lo]]
    at he
  rw [← integral_add_adjacent_intervals (ht.intervalIntegrable lo 0)
    (ht.intervalIntegrable 0 hi)]
  exact le_trans he (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hi' fun _ _ => sq_nonneg _))

theorem wave_growth (m t : ℝ) :
    2*t + m - 1/2 ≤ ∫ x in lo..hi, wave π m π t x ^ 2 := by
  have he := first_half_lower (wave_cont π m π t)
  rw [prim_wave pi_sin, show ideal π m 0 = 0 by simp [ideal],
    show arc π lo t 0 = t by
      rw [arc, show π*(0-lo) = π/2 by unfold lo; ring, sin_pi_div_two, mul_one]] at he
  linarith

theorem cost_scale (hkw : k^2 = 2*w^2) (f : ℝ → ℝ) :
    π^2 * cost w f = k^2 * cost (π / √2) f -
      (k^2 - π^2)*(∫ x in lo..hi, f x ^ 2) := by
  unfold cost
  rw [div_pow, Real.sq_sqrt (by norm_num), hkw]
  ring

/-- Above the transition, signed profiles can drive the cost below any
specified bound, even though their mass is held fixed. -/
theorem signed_unbounded (hkw : k^2 = 2*w^2) (hπ : π < k) (m B : ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ mass f = m ∧ cost w f < B := by
  have hs : 0 < k^2 - π^2 := sub_pos.mpr (pow_lt_pow_left₀ hπ pi_pos.le (by decide))
  let C := (k^2 * (π^2*m^2/4) - π^2*B) / (k^2 - π^2)
  let t := (C - m + 2)/2
  refine ⟨wave π m π t, wave_cont _ _ _ _, mass_wave pi_sin sin_pi _ _, ?_⟩
  have hc : C < (∫ x in lo..hi, wave π m π t x ^ 2) :=
    lt_of_lt_of_le (by unfold t; linarith) (wave_growth m t)
  have he := (div_lt_iff₀ hs).mp hc
  have hr : π^2 = 2*(π / √2)^2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  apply lt_of_mul_lt_mul_left _ (sq_nonneg π)
  rw [cost_scale hkw, critical_wave hr]
  linarith

end MathLab.Window

