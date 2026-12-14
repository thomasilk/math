import MathLab.Turn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
Sharp local response of one equally spaced average. The lower bound
uses the continuous sinc function. The upper bound stops short of the
first repetition of the discrete frequencies.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {m : ℕ} {u x X Y : ℝ}

theorem scaled_sine (hx : 0 ≤ x) (h : x ≤ X) (hX : X ≤ π) : sinc X * x ≤ sin x := by
  rcases eq_or_lt_of_le (hx.trans h) with h₀ | h₀
  · have hh : x = 0 := by linarith
    simp [hh]
  let a := x / X
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a ≤ 1 := (div_le_one h₀).mpr h
  have hax : a * X = x := div_mul_cancel₀ _ h₀.ne'
  have ht := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) π from ⟨le_rfl, pi_pos.le⟩)
    (show X ∈ Set.Icc (0 : ℝ) π from ⟨h₀.le, hX⟩)
    (sub_nonneg.mpr he) ha (sub_add_cancel _ _)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, hax] at ht
  rw [sinc_of_ne_zero h₀.ne']
  exact le_trans (le_of_eq (show sin X / X * x = a * sin X by unfold a; ring)) ht

theorem turn_chord (u : ℝ) : ‖turn u - 1‖ = 2 * |sin (π * u)| := by
  rw [turn, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), show 2 * π * u / 2 = π * u by ring]

theorem pulse_sine (hm : 0 < m) (u : ℝ) :
    (m : ℝ) * ‖pulse m u‖ * |sin (π * u)| = |sin (π * (u * m))| := by
  have hf : (m : ℂ) * pulse m u * (turn u - 1) = turn (u * m) - 1 := by
    rw [pulse, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0),
      geom_sum_mul, turn_nat]
  have h := congrArg (‖·‖) hf
  rw [norm_mul, norm_mul, Complex.norm_natCast, turn_chord, turn_chord] at h
  linarith only [h]

theorem pulse_lower (hm : 0 < m) (h : (m : ℝ) * |π * u| ≤ X) (hX : X ≤ π) :
    sinc X ≤ ‖pulse m u‖ := by
  by_cases hu : u = 0
  · have hp : pulse m u = 1 := by
      simp only [hu, pulse, turn_zero, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_ne_zero.mpr hm.ne')
    rw [hp, norm_one]
    exact sinc_le_one _
  have hx : 0 < (m : ℝ) * |π * u| := by positivity
  have he : |π * (u * m)| = (m : ℝ) * |π * u| := by
    rw [← mul_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), mul_comm]
  apply le_of_mul_le_mul_right _ hx
  calc
    _ ≤ sin ((m : ℝ) * |π * u|) := scaled_sine hx.le h hX
    _ = |sin (π * (u * m))| := by
      rw [abs_sin_eq_sin_abs_of_abs_le_pi (by rw [he]; exact h.trans hX), he]
    _ = _ := (pulse_sine hm u).symm
    _ ≤ (m : ℝ) * ‖pulse m u‖ * |π * u| := mul_le_mul_of_nonneg_left abs_sin_le_abs
      (by positivity)
    _ = _ := by ring

theorem pulse_upper (hm : 0 < m) (hy : 0 < Y) (hu : Y ≤ |π * u|)
    (h : |π * u| ≤ π / 2) :
    ‖pulse m u‖ ≤ 1 / ((m : ℝ) * sin Y) := by
  have hp := sin_pos_of_pos_of_lt_pi hy ((hu.trans h).trans_lt (by linarith [pi_pos]))
  have he : sin Y ≤ |sin (π * u)| := by
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (h.trans (half_le_self pi_pos.le))]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hu
  rw [le_div_iff₀ (by positivity), mul_left_comm, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [pulse_sine hm u]
  exact abs_sin_le_one _

end MathLab.Frequencies
