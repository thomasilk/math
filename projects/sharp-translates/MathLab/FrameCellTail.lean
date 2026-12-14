import MathLab.FrameFloor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Above an explicit index the missed fraction in a budget interval decreases.
This turns the small-budget problem into a finite calculation. -/
noncomputable section
namespace MathLab.Fill
open Real

open Set

def logMiss (h y : ℝ) : ℝ := (y-1)*log (1-h/y)

theorem logMiss_deriv {h y : ℝ} (hh : 0 < h) (hy : h < y) :
    HasDerivAt (logMiss h) (log (1-h/y)+(y-1)*(h/y^2/(1-h/y))) y := by
  have hp := hh.trans hy
  have hq := sub_pos.mpr ((div_lt_one hp).mpr hy)
  have f : HasDerivAt (fun z : ℝ => 1-h/z) (h/y^2) y := by
    simpa [Pi.div_def,neg_div] using
      (((hasDerivAt_const y h).div (hasDerivAt_id' y) hp.ne').const_sub (1:ℝ))
  have g : HasDerivAt (fun z : ℝ => z-1) 1 y := (hasDerivAt_id' y).sub_const 1
  have hi := g.mul (f.log hq.ne')
  rw [one_mul] at hi
  exact hi

theorem logMiss_sign {h y : ℝ} (hh : 0 < h) (hy : h < y) (hc : h ≤ (2-h)*y) :
    deriv (logMiss h) y ≤ 0 := by
  have hp := hh.trans hy
  have hq := div_pos hh hp
  have hu := (div_lt_one hp).mpr hy
  have he := log_survival hq hu
  rw [(logMiss_deriv hh hy).deriv]
  have hv : (y-1)*(h/y^2/(1-h/y)) ≤ 2*(h/y)/(2-h/y) := by
    have hu' := sub_pos.mpr hu
    have h₂ : 0 < 2-h/y := by linarith
    field_simp
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [hc]
  linarith only [hv,he]

theorem logMiss_late {h b : ℝ} (hh : 0 < h) (hh' : h < 2)
    (hb : 2 ≤ b) (hc : h ≤ (2-h)*b) :
    AntitoneOn (logMiss h) (Ici b) := by
  have hd {y : ℝ} (hy : y ∈ Ici b) : h < y := hh'.trans_le (hb.trans hy)
  apply antitoneOn_of_deriv_nonpos (convex_Ici b)
  · exact fun _ h => (logMiss_deriv hh (hd h)).continuousAt.continuousWithinAt
  · exact fun _ h =>
      (logMiss_deriv hh (hd (interior_subset h))).differentiableAt.differentiableWithinAt
  · intro y hy
    have hi := interior_subset hy
    exact logMiss_sign hh (hd hi)
      (hc.trans (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hh'.le)))

end MathLab.Fill
