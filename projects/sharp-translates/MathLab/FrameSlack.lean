import MathLab.FrameRoundVisible
import MathLab.FrameOptimalRate

/-! Move the active fraction just to the right of the smaller root.
The moment inequality then has room for rational approximation. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c m p r s : ℝ}

theorem right_slack (hc : 0 < c) (hle : c ≤ a)
    (hr : 0 < r) (hr' : r < 1)
    (he : r*(1-r)*(m-a^2) = (c-r*a)^2)
    (hs : r < s) (ha : s*a < c) :
    (c-s*a)^2 < s*(1-s)*(m-a^2) := by
  have h₁ : r*(c-s*a) < s*(c-r*a) := by linarith only [mul_lt_mul_of_pos_right hs hc]
  have h₂ : (1-r)*(c-s*a) ≤ (1-s)*(c-r*a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hs.le)]
  have hp := sub_pos.mpr ha
  have h₃ := mul_lt_mul_of_pos_right h₁ (mul_pos (sub_pos.mpr hr') hp)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (le_trans (mul_nonneg hr.le hp.le) h₁.le)
  apply lt_of_mul_lt_mul_left _ (mul_pos hr (sub_pos.mpr hr')).le
  linarith only [h₃,h₄,congrArg (fun z => s*(1-s)*z) he]

theorem fit_energy (hs : 0 < s) (hs' : s < 1) (hp : 0 < p)
    (h : (c-s*a)^2 < s*(1-s)*(m-a^2)) :
    s*(c*p/s)^2+(1-s)*((a-c)*p/(1-s))^2 < m*p^2 := by
  have h₁ := sub_pos.mpr hs'
  field_simp
  linarith only [h]

end Stars.Two

end MathLab.Fill
