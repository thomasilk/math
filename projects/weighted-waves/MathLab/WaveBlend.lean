module

public import MathLab.WaveMixture

/-! Convert a combination of slice moments to a single actual integral.
The required mass factors are positive and depend only on the power and dimension. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Metric MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

def blend (l : ℕ) (a b c : ℝ) (w : E) :=
  ∫ t in ball (0:E) 1, (↑(a+b*(1-‖t‖^2)+c*(1-‖t‖^2)^l : ℝ) : ℂ) * plane w t

theorem blend_values (l : ℕ) (a b c : ℝ) (w : E) :
    blend l a b c w = (a:ℂ)*ballValue 0 w + b*ballValue 1 w + c*ballValue l w := by
  let f := fun (k : ℕ) (d : ℝ) (t : E) => (d:ℂ) * (↑((1-‖t‖^2)^k : ℝ) * plane w t)
  have hc : ∀ k d, IntegrableOn (f k d) (ball (0:E) 1) := by
    intro k d
    apply ball_int
    unfold f plane
    fun_prop
  have hv : ∀ k d, (∫ t in ball (0:E) 1, f k d t) = (d:ℂ)*ballValue k w := by
    intro k d
    unfold f
    rw [integral_const_mul]
    rfl
  have hh : IntegrableOn (fun t => f 0 a t + f 1 b t) (ball (0:E) 1) :=
    (hc 0 a).add (hc 1 b)
  rw [← hv,← hv,← hv,← integral_add (hc 0 a) (hc 1 b),← integral_add hh (hc l c),blend]
  apply integral_congr_ae
  filter_upwards with t
  simp only [f,pow_zero,pow_one,ofReal_add,ofReal_mul,ofReal_one]
  ring

theorem scale_value (hd : Module.finrank ℝ E = 2*m+1) (k : ℕ) (d : ℝ) (w : E) :
    (↑(d/mass (Cross m) k) : ℂ)*ballValue k w =
      exp (-(I*‖w‖)) * (d*band ‖w‖ (m+k)) := by
  have hn := ofReal_ne_zero.mpr (mass_pos (E := Cross m) k).ne'
  rw [ofReal_div,ball_slice hd,band]
  field_simp

theorem blend_zero (hd : Module.finrank ℝ E = 2*m+1)
    (l : ℕ) (a b c : ℝ) (w : E)
    (he : (a:ℂ)*band ‖w‖ m + b*band ‖w‖ (m+1) + c*band ‖w‖ (m+l) = 0) :
    blend l (a/mass (Cross m) 0) (b/mass (Cross m) 1) (c/mass (Cross m) l) w = 0 := by
  rw [blend_values,scale_value hd,scale_value hd,scale_value hd,← mul_add,← mul_add,
    Nat.add_zero,he,mul_zero]

theorem blended (hd : Module.finrank ℝ E = 2*m+1) (w : E)
    (hw : threshold m < ‖w‖) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ blend 3 a b c w = 0 := by
  have hr : 0 < ‖w‖ := (Real.sqrt_nonneg _).trans_lt hw
  refine ⟨_,_,_,div_pos (mul_pos (A_pos (m+1)) (B_pos m)) (mass_pos (E := Cross m) 0),
    div_pos (middle_pos hw) (mass_pos (E := Cross m) 1),
    div_pos (pow_pos hr 4) (mass_pos (E := Cross m) 3),?_⟩
  apply blend_zero hd
  rw [ofReal_pow]
  exact cancel_three _ _

end MathLab.Waves

