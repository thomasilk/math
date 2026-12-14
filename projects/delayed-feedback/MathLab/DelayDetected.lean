import MathLab.DelayExact
import MathLab.DelayMoments
import MathLab.DelayExistence

/-! In the explicit examples every coordinate is visible. Reading the kth coordinate of a shifted input tests a sum of two times. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem detects (d k : ℕ) (y : Seqs) :
    observe ((device d ^ k) y) ≠ 0 ↔ y k ≠ 0 := by
  rw [device, observe_power, mul_ne_zero_iff, and_iff_right]
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (heights_pos _ _ _).ne')

theorem detects_power (d j k : ℕ) (y : Seqs) :
    ((device d ^ j) y) k ≠ 0 ↔ y (k+j) ≠ 0 := by
  rw [← detects d k, ← mul_apply_eq_comp, ← pow_add, detects]

theorem period (d i : ℕ) :
    observe ((device d ^ i) (feed d)) ≠ 0 ↔ d+1 ∣ i+1 :=
  support_iff (rate_finite d) (measured_earlier d) (exact_stability d).1
    (by rw [measured_first]; exact one_ne_zero) i

theorem powered_input (d j k : ℕ) :
    ((device d ^ j) (feed d)) k ≠ 0 ↔ d+1 ∣ k+j+1 := by
  rw [← detects d k, ← mul_apply_eq_comp, ← pow_add, period]

end MathLab.Delay
