import MathLab.FrameRateLoss
import MathLab.FrameGuaranteed
import MathLab.FrameObstructions

/-! The exact worst loss for the two unrounded tolerances. -/
noncomputable section
namespace MathLab.Fill
open Real

open Stars.Two

def baseA (b : ℝ) : ℝ := 1-5*(b^4)⁻¹
def baseC (b : ℝ) : ℝ := baseA b - ((b^4)⁻¹)^2
def baseM (b : ℝ) : ℝ := 1+9*(b^4)⁻¹
def baseR (b : ℝ) : ℝ := rate (baseA b) (baseC b) (baseM b)
def gap (b L : ℝ) : ℝ := loss (baseC b) (baseR b) L

theorem raw_bounds {b : ℝ} (hb : 2 ≤ b) :
    Raw (b^4)⁻¹ (baseA b) (baseC b) (baseM b) (baseR b) := by
  have hp : 0 < b := by linarith
  apply raw_sandwich (by positivity)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 4
  norm_num at hh
  rw [one_div]
  exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr hh

theorem gap_failure {b L w : ℝ} (hb : 2 ≤ b) (hL : 0 ≤ L) (hw : w < gap b L) :
    costly (baseA b) (baseC b) (baseM b) L (1-w) := by
  have H := raw_bounds hb
  apply budget_obstruction H.input H.input' H.full' H.ceiling.le hL
  unfold gap baseR loss at hw
  linarith only [hw]

theorem gap_sides {b L : ℝ} (hb : 2 ≤ b) (hL : 0 < L) :
    19-196*(b^4)⁻¹-84/L ≤ b^4*(gap b L-exp (-L)) ∧
    b^4*(gap b L-exp (-L)) ≤ 19 := by
  have h := (raw_bounds hb).bracket hL
  rw [div_inv_eq_mul,mul_comm _ (b^4)] at h
  exact h

end MathLab.Fill
