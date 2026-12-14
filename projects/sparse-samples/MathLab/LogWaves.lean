import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Variation of absolutely summable complex powers on the logarithmic scale.
A half derivative in the coefficients suffices. The power bound uses any
common upper bound on the real parts, including the supremum if unattained.
-/
noncomputable section
namespace MathLab.Sampling
open Real

/-- A single term c x^(p-1) written without a branch of the complex logarithm. -/
def wave (p c : ℂ) (x : ℝ) : ℂ := c * Complex.exp ((log x : ℂ) * (p - 1))

theorem wave_norm (p c : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖wave p c x‖ = ‖c‖ * x ^ (p.re - 1) := by
  rw [wave, norm_mul, Complex.norm_exp, rpow_def_of_pos hx]
  simp

theorem exp_holder {w : ℂ} (hw : w.re ≤ 0) : ‖Complex.exp w - 1‖ ≤ 2 * √‖w‖ := by
  rcases le_total ‖w‖ 1 with h | h
  · have hs : ‖w‖ ≤ √‖w‖ := le_sqrt_of_sq_le (by nlinarith [norm_nonneg w])
    exact (Complex.norm_exp_sub_one_le h).trans (by gcongr)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, norm_one]
  linarith only [one_le_sqrt.mpr h, exp_le_one_iff.mpr hw]

theorem wave_shift {p : ℂ} (c : ℂ) {x y B : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hp : p.re ≤ B) (hB : B ≤ 1) :
    ‖wave p c y - wave p c x‖ ≤
      ‖c‖ * √‖p - 1‖ * (2 * x ^ (B - 1) * √(log y - log x)) := by
  have hx' : 0 < x := by linarith
  have hl := sub_nonneg.mpr (log_le_log hx' hxy)
  let w := ((log y - log x : ℝ) : ℂ) * (p - 1)
  have hw : w.re ≤ 0 := by
    simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re, Complex.one_re]
    exact mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr (hp.trans hB))
  have hd : wave p c y - wave p c x = wave p c x * (Complex.exp w - 1) := by
    unfold wave
    rw [mul_sub _ (Complex.exp w) 1, mul_one, mul_assoc _ _ (Complex.exp w), ← Complex.exp_add]
    congr 3
    unfold w
    rw [Complex.ofReal_sub]
    ring
  have hn : ‖w‖ = (log y - log x) * ‖p - 1‖ := by
    unfold w
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
  rw [hd, norm_mul, wave_norm _ _ hx']
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hx (sub_le_sub hp (le_refl 1))) (norm_nonneg c))
    (exp_holder hw) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [hn, sqrt_mul hl]
  ring

end MathLab.Sampling
