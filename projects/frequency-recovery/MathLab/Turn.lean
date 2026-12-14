import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
The response of an m-point equally weighted average to a single wave.
All distances here are in turns, so an integer has phase one.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

def turn (u : ℝ) : ℂ := Complex.exp (Complex.I * ↑(2 * π * u))

theorem turn_add (u v : ℝ) : turn (u + v) = turn u * turn v := by
  simp only [turn, mul_add, Complex.ofReal_add, Complex.exp_add]

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]

@[simp] theorem turn_norm (u : ℝ) : ‖turn u‖ = 1 := by
  rw [turn, mul_comm, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem turn_int (q : ℤ) : turn q = 1 := by
  rw [turn]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I q using 2
  ring

theorem turn_round (u : ℝ) : turn u = turn (u - round u) := by
  nth_rw 1 [← sub_add_cancel u (round u : ℝ), turn_add, turn_int, mul_one]

theorem turn_nat (u : ℝ) (l : ℕ) : turn (u * l) = (turn u) ^ l := by
  rw [turn, turn, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem turn_dist_le (u : ℝ) : ‖turn u - 1‖ ≤ 2 * π * |u| := by
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * u)).trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]

theorem turn_dist (u : ℝ) : 4 * |u - round u| ≤ ‖turn u - 1‖ := by
  rw [turn_round, turn, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : 2 * π * (u - round u) / 2 = π * (u - round u) := by ring
  rw [he]
  have h : |π * (u - round u)| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    calc
      _ ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round _) pi_pos.le
      _ = _ := by ring
  have ht := mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at ht
  linarith only [ht]

def pulse (m : ℕ) (u : ℝ) : ℂ :=
  (∑ l ∈ Finset.range m, turn u ^ l) / m

variable {m : ℕ}

theorem pulse_le (hm : 0 < m) (u : ℝ) : ‖pulse m u‖ ≤ 1 := by
  rw [pulse, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < m)]
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem pulse_dist (hm : 0 < m) (u : ℝ) :
    2 * (m : ℝ) * ‖pulse m u‖ * |u - round u| ≤ 1 := by
  have hf : (m : ℂ) * pulse m u * (turn u - 1) = turn u ^ m - 1 := by
    rw [pulse, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0), geom_sum_mul]
  have h := (congrArg (‖·‖) hf).le.trans (norm_sub_le _ _)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, turn_norm, one_pow, norm_one] at h
  have h' := (mul_le_mul_of_nonneg_left (turn_dist u)
    (by positivity : 0 ≤ (m : ℝ) * ‖pulse m u‖)).trans h
  linarith only [h']

end MathLab.Frequencies
