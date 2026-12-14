import MathLab.SaturatedSine

/-!
For k ≥ π the optimal nonnegative profile fits inside the interval
as a translated cosine bump. Its width is exactly π/k. The cost
is unchanged by any translation for which the bump still fits.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real
variable {k m w c x : ℝ} {f : ℝ → ℝ}

def fills (k m c x : ℝ) := (m/2) * (1 + sat (k*(x-c)))
def bump (k m c x : ℝ) := k * cap m (fills k m c x)
def Fits (k c : ℝ) : Prop := k*(lo-c) ≤ -(π/2) ∧ π/2 ≤ k*(hi-c)

theorem fits_center (hk : π ≤ k) : Fits k 0 :=
  by unfold Fits lo hi; constructor <;> linarith

theorem cap_fills (k c x : ℝ) (hm : 0 ≤ m) :
    cap m (fills k m c x) = m/2 * √(1 - sat (k*(x-c))^2) := by
  have he : fills k m c x * (m - fills k m c x) =
      (m/2)^2 * (1 - sat (k*(x-c))^2) := by unfold fills; ring
  rw [cap, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem fills_has (k c x : ℝ) (hm : 0 ≤ m) : HasDerivAt (fills k m c) (bump k m c x) x := by
  have hh := (((sat_has (k*(x-c))).comp x
    (((hasDerivAt_id' x).sub_const c).const_mul k)).const_add 1).const_mul (m/2)
  apply hh.congr_deriv
  rw [bump, cap_fills k c x hm]
  ring

theorem bump_cont (k m c : ℝ) : Continuous (bump k m c) := by
  have hc : Continuous (fills k m c) :=
    continuous_const.mul (continuous_const.add (sat_cont.comp
      (continuous_const.mul (continuous_id'.sub continuous_const))))
  exact continuous_const.mul ((cap_cont _).comp hc)

theorem bump_nonneg (hk : 0 ≤ k) (m c x : ℝ) : 0 ≤ bump k m c x :=
  mul_nonneg hk (sqrt_nonneg _)

theorem bump_inside (hm : 0 ≤ m) (hx : |k*(x-c)| ≤ π/2) :
    bump k m c x = (k*m/2) * cos (k*(x-c)) := by
  have hy : k*(x-c) ∈ Icc (-(π/2)) (π/2) := abs_le.mp hx
  rw [bump, cap_fills k c x hm, sat_mid hy,
    show 1 - sin (k*(x-c))^2 = cos (k*(x-c))^2 by linarith [sin_sq_add_cos_sq (k*(x-c))],
    sqrt_sq (cos_nonneg_of_mem_Icc hy)]
  ring

theorem bump_outside (hm : 0 ≤ m) (hx : π/2 ≤ |k*(x-c)|) :
    bump k m c x = 0 := by
  rw [bump, cap_fills k c x hm]
  rcases le_abs.mp hx with ha | hb
  · rw [sat_right ha]
    norm_num
  · rw [sat_left (le_neg.mp hb)]
    norm_num

theorem fills_left (hc : Fits k c) (m : ℝ) : fills k m c lo = 0 := by
  simp [fills, sat_left hc.1]
theorem fills_right (hc : Fits k c) (m : ℝ) : fills k m c hi = m := by
  rw [fills, sat_right hc.2]; ring

theorem prim_bump (hc : Fits k c) (hm : 0 ≤ m) (x : ℝ) :
    prim (bump k m c) lo x = fills k m c x := by
  rw [prim, integral_eq_sub_of_hasDerivAt (fun y _ => fills_has k c y hm)
    ((bump_cont _ _ _).intervalIntegrable _ _), fills_left hc, sub_zero]

theorem mass_bump (hc : Fits k c) (hm : 0 ≤ m) : mass (bump k m c) = m := by
  rw [mass, prim_bump hc hm, fills_right hc]

theorem defect_bump (hc : Fits k c) (hm : 0 ≤ m) :
    defect k (bump k m c) = fun _ => 0 := by
  ext x
  rw [defect, mass_bump hc hm, prim_bump hc hm]
  exact sub_self _

theorem cost_bump (hc : Fits k c) (hm : 0 ≤ m) (hk : 0 < k) (hkw : k^2 = 2*w^2) :
    cost w (bump k m c) = π*k*m^2/4 := by
  have hf := bump_cont k m c
  have hp := fun x (_ : x ∈ Icc lo hi) => bump_nonneg hk.le m c x
  rw [square_exact hf hkw (mass_pos_or_zero hp) (stays_between hf hp), mass_bump hc hm,
    defect_bump hc hm]
  simp

/-- Translated and clipped cosines are global minimizers among continuous
nonnegative profiles whenever the support fits in the interval. -/
theorem clipped_min (hc : Fits k c) (hk : 0 < k) (hkw : k^2 = 2*w^2)
    (hf : Continuous f) (hp : ∀ x ∈ Icc lo hi, 0 ≤ f x) :
    cost w (bump k (mass f) c) ≤ cost w f := by
  rw [cost_bump hc (mass_pos_or_zero hp) hk hkw]
  exact cost_cap_lower hf hp hkw

end MathLab.Window

