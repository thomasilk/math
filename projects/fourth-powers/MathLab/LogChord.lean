import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Sharp logarithmic interpolation in reciprocal coordinates. The constant 2
will allow a square-root error on a fourth-power grid. All logarithms are
natural. The parameters a and b are the fourth roots of the two endpoints.
-/
noncomputable section
namespace MathLab.Grid
open Real Set

/-- Average log on a positive interval is at most log at its midpoint.
Integrate its tangent bound by comparing explicit primitives. -/
theorem entropy_chord {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y * log y - x * log x ≤ (y - x) * (1 + log ((x + y) / 2)) := by
  let m := (x + y) / 2
  have hm : 0 < m := by unfold m; linarith
  let f (z : ℝ) := z * log z - z * (1 + log m) - (z - m) ^ 2 / (2 * m)
  let g (z : ℝ) := log (z / m) - (z / m - 1)
  have hd {z : ℝ} (hz : 0 < z) : HasDerivAt f (g z) z := by
    have d := hasDerivAt_id' z
    have h := ((d.mul (hasDerivAt_log hz.ne')).sub (d.mul_const (1 + log m))).sub
      (((d.sub_const m).pow 2).div_const (2*m))
    convert h using 1
    dsimp [g]
    rw [log_div hz.ne' hm.ne']
    field_simp
    ring
  have hanti : AntitoneOn f (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ioi 0)
      (fun z hz => (hd hz).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun z hz => (hd (interior_subset hz)).hasDerivWithinAt
    · exact fun z hz => sub_nonpos.mpr (log_le_sub_one_of_pos
        (div_pos (show 0 < z from interior_subset hz) hm))
  have h := hanti hx (hx.trans_le hxy) hxy
  have hs : (y - m) ^ 2 = (x - m) ^ 2 := by unfold m; ring
  dsimp only [f] at h
  rw [hs] at h
  change _ ≤ (y - x) * (1 + log m)
  linarith only [h]

/-- G is the excess slope of the primitive of log on a reciprocal pair.
The lower bound uses the logarithmic mean, the upper uses the midpoint. -/
theorem slope_bounds {u : ℝ} (hu : 1 < u) :
    let c := (u + u⁻¹) / 2
    let s := (u - u⁻¹) / 2
    1 ≤ c * log u / s ∧ c * log u / s ≤ 1 + log c := by
  dsimp only
  have hpos : 0 < u := by linarith
  have hi : u⁻¹ < u := (inv_lt_one_of_one_lt₀ hu).trans hu
  have hp : 0 < (u - u⁻¹) / 2 := by linarith
  constructor
  · rw [le_div_iff₀ hp]
    have h := le_log_one_add_of_nonneg (show 0 ≤ u ^ 2 - 1 by nlinarith)
    rw [add_sub_cancel, log_pow, sub_add_eq_add_sub] at h
    norm_num at h
    have h' := (div_le_iff₀ (by nlinarith : 0 < u ^ 2 + 2 - 1)).mp h
    field_simp
    nlinarith only [h']
  · rw [div_le_iff₀ hp]
    have h := entropy_chord (inv_pos.mpr hpos) hi.le
    rw [log_inv, add_comm u⁻¹ u] at h
    linarith only [h]

/-- The nonconstant part of the bound is a scalar entropy inequality.
No restriction relating r to the interval is needed. -/
theorem entropy_control {G c r : ℝ} (hG : 1 ≤ G) (hGc : G ≤ 1 + log c)
    (hc : 0 < c) (hr : 0 < r) :
    (r - 1) * G - r * log r ≤ (c - 1) ^ 2 / c := by
  rcases le_total r 1 with h | h
  · have h₁ := mul_le_mul_of_nonpos_left hG (sub_nonpos.mpr h)
    have h₂ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hr) hr.le
    rw [mul_sub, mul_inv_cancel₀ hr.ne'] at h₂
    exact (show (r - 1) * G - r * log r ≤ 0 by linarith only [h₁, h₂]).trans
      (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hGc (sub_nonneg.mpr h)
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hc hr)) hr.le
  rw [log_div hc.ne' hr.ne', mul_sub r (c / r), mul_div_cancel₀ c hr.ne'] at h₂
  have h₃ := one_sub_inv_le_log_of_pos hc
  rw [show (c - 1) ^ 2 / c = c - 1 - (1 - c⁻¹) by field_simp]
  linarith only [h₁, h₂, h₃]

/-- A symmetric parameterization of the interpolation problem. -/
theorem normalized_gap {u r : ℝ} (hu : 1 < u) (hr : 0 < r) :
    let c := (u + u⁻¹) / 2
    let s := (u - u⁻¹) / 2
    s * log u / c + (r - 1) * (c * log u / s) - r * log r -
      (r - 1) ^ 2 / r * (log u / (2 * s * c)) ≤ 2 * (c - 1) := by
  let c := (u + u⁻¹) / 2
  let s := (u - u⁻¹) / 2
  have hp : 0 < u := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < s := by unfold s; linarith [inv_lt_one_of_one_lt₀ hu]
  have hl := log_pos hu
  have hlog : log u ≤ s := (self_le_sinh_iff.mpr hl.le).trans_eq (sinh_log hp)
  have hmain : s * log u / c ≤ s ^ 2 / c :=
    div_le_div_of_nonneg_right (by rw [sq]; gcongr) hc.le
  have hsum : s ^ 2 / c + (c - 1) ^ 2 / c = 2 * (c - 1) := by
    have sqid : c ^ 2 - s ^ 2 = 1 := by unfold c s; field_simp; ring
    rw [← add_div, div_eq_iff hc.ne']
    linarith only [sqid]
  obtain ⟨hlow, hhigh⟩ := slope_bounds hu
  have hcst := entropy_control hlow hhigh hc hr
  have hrem : 0 ≤ (r - 1) ^ 2 / r * (log u / (2 * s * c)) := by positivity
  dsimp only
  unfold c s at hmain hsum hrem
  linarith only [hmain, hcst, hrem, hsum]

end MathLab.Grid

namespace MathLab.Grid
open Real

/-- Left endpoint weight for a chord in reciprocal coordinates. -/
noncomputable def leftWeight (x y z : ℝ) : ℝ := x * (y - z) / (z * (y - x))

private theorem weight_ratio {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    let u := b / a
    let r := t / (a * b)
    1 - 2 * leftWeight (a ^ 4) (b ^ 4) (t ^ 2) =
      (r ^ 2 * (u ^ 4 + 1) - 2 * u ^ 2) / (r ^ 2 * (u ^ 4 - 1)) := by
  have hb := ha.trans hab
  have h₁ : 0 < b ^ 4 - a ^ 4 := sub_pos.mpr (by gcongr)
  have h₂ : 0 < (b/a) ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ ((one_lt_div ha).mpr hab) (by decide))
  dsimp only [leftWeight]
  field_simp
  ring

private theorem ratio_gap {u r : ℝ} (hu : 1 < u) (hr : 0 < r) :
    r * ((r ^ 2 * (u ^ 4 + 1) - 2 * u ^ 2) / (r ^ 2 * (u ^ 4 - 1)) * log u -
      log r) ≤ 2 * ((u + u⁻¹) / 2 - 1) := by
  have hp : 0 < u := by linarith
  have h₁ : 0 < u ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hu (by decide))
  have h₂ : 0 < u - u⁻¹ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hu).trans hu)
  have h₃ : 0 < u ^ 2 - 1 := by nlinarith
  refine le_trans (le_of_eq ?_) (normalized_gap hu hr)
  field_simp [h₃.ne']
  ring

/-- Logarithmic interpolation error, scaled by the square root t of the
observation point. The estimate even holds for positive t outside the cell. -/
theorem log_chord {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    let w := leftWeight (a ^ 4) (b ^ 4) (t ^ 2)
    t * (w * log (a ^ 4) + (1 - w) * log (b ^ 4) - log (t ^ 2)) ≤ 2 * (b - a) ^ 2 := by
  have hb := ha.trans hab
  let w := leftWeight (a ^ 4) (b ^ 4) (t ^ 2)
  have h := ratio_gap ((one_lt_div ha).mpr hab) (show 0 < t / (a * b) by positivity)
  rw [← weight_ratio ha hab ht] at h
  calc t * (w * log (a ^ 4) + (1 - w) * log (b ^ 4) - log (t ^ 2)) =
        2 * (a * b) * (t / (a * b) * ((1 - 2 * w) * log (b / a) - log (t / (a * b)))) := by
          rw [log_pow, log_pow, log_pow, log_div hb.ne' ha.ne',
            log_div ht.ne' (mul_pos ha hb).ne', log_mul ha.ne' hb.ne']
          push_cast
          field_simp
          ring
    _ ≤ 2 * (a * b) * (2 * ((b / a + (b / a)⁻¹) / 2 - 1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * (b - a) ^ 2 := by field_simp; ring

end MathLab.Grid
