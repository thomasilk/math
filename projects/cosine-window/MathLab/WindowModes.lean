import MathLab.WindowStability

/-!
Sharpness witnesses for both stability estimates. For each integer mode
we perturb the primitive by a sine vanishing at the endpoints. Its effect
on the energy is exact. The first mode treats the original problem and
the second preserves the half-mass constraint.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real
variable {k q w t : ℝ}

def wave (k m q t : ℝ) : ℝ → ℝ := profile k m + speed q lo t

theorem wave_cont (k m q t : ℝ) : Continuous (wave k m q t) :=
  (profile_cont _ _).add (speed_cont _ _ _)

theorem prim_wave (h : sin (k*hi) ≠ 0) (m q t x : ℝ) :
    prim (wave k m q t) lo x = ideal k m x + arc q lo t x + m/2 := by
  have hd : ∀ y ∈ uIcc lo x, HasDerivAt (ideal k m + arc q lo t) (wave k m q t y) y :=
    fun y _ => (ideal_has k m y).add (arc_has q lo t y)
  rw [prim, integral_eq_sub_of_hasDerivAt hd ((wave_cont _ _ _ _).intervalIntegrable _ _)]
  simp [ideal_lo h]

theorem mass_wave (h : sin (k*hi) ≠ 0) (hq : sin q = 0) (m t : ℝ) :
    mass (wave k m q t) = m := by
  rw [mass, prim_wave h, ideal_hi h]
  simp only [arc, unit_length, mul_one, hq]
  ring

theorem speed_eq (h : sin (k*hi) ≠ 0) (hq : sin q = 0) (m t : ℝ) :
    errorRate k (wave k m q t) = speed q lo t := by
  rw [errorRate, mass_wave h hq, wave, add_sub_cancel_left]

theorem arc_eq (h : sin (k*hi) ≠ 0) (hq : sin q = 0) (m t : ℝ) :
    errorPath k (wave k m q t) = arc q lo t := by
  ext x
  rw [errorPath, Pi.sub_apply, centered, prim_wave h, mass_wave h hq]
  ring

theorem action_mode (hq : sin q = 0) (t : ℝ) :
    action q lo hi (arc q lo t) (speed q lo t) = 0 := by
  rw [action_split (arc_has q lo t) (speed_cont _ _ _) (arc_has q lo t)
    (speed_has _ _ _) (a := lo) (b := hi) rfl rfl]
  simp [action, arc, unit_length, hq]

theorem cost_wave (hkw : k^2 = 2*w^2) (h : sin (k*hi) ≠ 0)
    (hq : sin q = 0) (hq' : q ≠ 0) (m t : ℝ) :
    cost w (wave k m q t) =
      minimumCost w k * m^2 + (1 - k^2/q^2) * deviation k (wave k m q t) := by
  rw [cost_exact (wave_cont _ _ _ _) hkw h, mass_wave h hq,
    arc_eq h hq, speed_eq h hq, deviation, speed_eq h hq]
  have hm := action_mode hq t
  unfold action at hm ⊢
  rw [sub_eq_zero.mp hm]
  field_simp

theorem wave_pos (h : sin (k*hi) ≠ 0) (hq : sin q = 0) (hq' : q ≠ 0) (m : ℝ) (ht : t ≠ 0) :
    0 < deviation k (wave k m q t) := by
  apply deviation_pos k (wave_cont _ _ _ _) (x := lo) ⟨le_rfl, lo_lt_hi.le⟩
  rw [mass_wave h hq, wave, Pi.add_apply]
  simpa [speed] using mul_ne_zero ht hq'

/-- The factor 1 − k²/π² is attained at every nonzero first-mode amplitude. -/
theorem first_mode (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π) (m : ℝ) (ht : t ≠ 0) :
    let f := wave k m π t
    Continuous f ∧ mass f = m ∧ 0 < deviation k f ∧
      cost w f = minimumCost w k * m^2 + (1 - k^2/π^2) * deviation k f := by
  have h := sin_hi hk hπ
  exact ⟨wave_cont _ _ _ _, mass_wave h sin_pi _ _, wave_pos h sin_pi pi_ne_zero m ht,
    cost_wave hkw h sin_pi pi_ne_zero m t⟩

/-- The factor 1 − k²/(4π²) is attained at every nonzero second-mode amplitude,
and the two halves still have the same mass. -/
theorem second_mode (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π) (m : ℝ) (ht : t ≠ 0) :
    let f := wave k m (2*π) t
    Continuous f ∧ mass f = m ∧ prim f lo 0 = m/2 ∧ 0 < deviation k f ∧
      cost w f = minimumCost w k * m^2 + (1 - k^2/(4*π^2)) * deviation k f := by
  have h := sin_hi hk hπ
  have hz : 2*π ≠ 0 := by positivity
  refine ⟨wave_cont _ _ _ _, mass_wave h sin_two_pi _ _, ?_,
    wave_pos h sin_two_pi hz m ht, ?_⟩
  · rw [prim_wave h, show ideal k m 0 = 0 by simp [ideal]]
    have he : arc (2*π) lo t 0 = 0 := by
      rw [arc, show 2*π*(0-lo) = π by unfold lo; ring, sin_pi, mul_zero]
    rw [he, add_zero, zero_add]
  · have hh := cost_wave hkw h sin_two_pi hz m t
    rw [show (2*π)^2 = 4*π^2 by ring] at hh
    exact hh

end MathLab.Window

