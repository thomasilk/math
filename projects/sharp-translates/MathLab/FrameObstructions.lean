import MathLab.FrameBarrier
import MathLab.FrameFlat
import MathLab.FrameRateClosed

/-! Cyclic examples match the count and budget bounds in the limit. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c m w L : ℝ} {p : ℚ} {t : ℕ}

theorem count_obstruction (hc : 0 < c) (hle : c ≤ a) (ha : a ≤ 1) (hm : a^2 ≤ m)
    (hp : 0 < (p:ℝ)) (hpa : a*p ≤ 1) (hw : guaranteed (rate a c m) c 1 p t < w) :
    hard a c m p t w := by
  rcases hm.eq_or_lt with he|hl
  · subst m
    have ha' := hc.trans_le hle
    have hcp : c*p ≤ c/a := (le_div_iff₀ ha').mpr
      (by linarith only [mul_le_mul_of_nonneg_left hpa hc.le])
    have hi : c*p/(c/a) = a*p := by field_simp
    apply flat_optimal hc hle ha hp hpa
    simpa only [guaranteed,flat_rate hc hle,mul_one,max_eq_left hcp,hi] using hw
  exact fixed_optimal hc hle ha hl hp hpa hw

theorem budget_obstruction (hc : 0 < c) (hle : c ≤ a) (ha : a ≤ 1) (hm : a^2 ≤ m)
    (hL : 0 ≤ L) (hw : rate a c m * (1-exp (-(L*c/rate a c m))) < w) :
    costly a c m L w := by
  exact cost_barrier hc (rate_pos hc hle hm)
    (fun _ _ hp hpa hi => count_obstruction hc hle ha hm hp hpa hi) hL hw

end Stars.Two

end MathLab.Fill
