module

public import MathLab.WaveMass

/-! From a Fourier integral on an odd-dimensional ball to a one-variable
moment. The cross-sectional mass and the change of phase are both nonzero. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open MeasureTheory Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

def ballValue (k : ℕ) (w : E) : ℂ :=
  ∫ t in ball (0:E) 1, (↑((1-‖t‖^2)^k : ℝ) : ℂ) * exp (I*↑(inner ℝ w t))

theorem origin (k : ℕ) : ballValue k (0:E) ≠ 0 := by
  simp only [ballValue,inner_zero_left,ofReal_zero,mul_zero,exp_zero,mul_one]
  rw [show (∫ t in ball (0:E) 1, (↑((1-‖t‖^2)^k : ℝ) : ℂ)) = ↑(mass E k)
    from integral_ofReal (𝕜 := ℂ) (f := fun t : E => (1-‖t‖^2)^k)]
  exact ofReal_ne_zero.mpr (mass_pos (E := E) k).ne'

theorem ball_axis (k : ℕ) (w : E) (U : Full m ≃ₗᵢ[ℝ] E)
    (hu : U (WithLp.toLp 2 (‖w‖,0)) = w) :
    ballValue k w =
      ∫ s : ℝ, (↑(∫ y : Cross m, cap k (1-s^2) y) : ℂ)*exp (I*↑(‖w‖*s)) := by
  let f := fun t : E => (↑((1-‖t‖^2)^k : ℝ) : ℂ) * exp (I*↑(inner ℝ w t))
  have hg : Integrable ((ball 0 1).indicator f) :=
    (integrable_indicator_iff measurableSet_ball).mpr (ball_int (by unfold f; fun_prop))
  rw [ballValue,← integral_indicator measurableSet_ball,sliced U _ hg]
  apply integral_congr_ae
  filter_upwards with s
  have hc : (∫ y : Cross m, (↑(cap k (1-s^2) y) : ℂ)) =
      (↑(∫ y : Cross m, cap k (1-s^2) y) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun y : Cross m => cap k (1-s^2) y)
  rw [← hc,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  have he : s^2+‖y‖^2 < 1 ↔ ‖y‖^2 < 1-s^2 := by constructor <;> intro hh <;> linarith
  simp only [Set.indicator,on_ball,U.norm_map,axis_norm,he,cap,axis_inner w U hu,f]
  split
  · rw [← sub_sub]
  · simp

theorem phase_split (r s : ℝ) :
    exp (I*↑(r*s)) = exp (-(I*r)) * phase (2*I*r) s := by
  rw [phase,← exp_add,ofReal_mul]
  congr 1
  ring

theorem ball_slice (hd : Module.finrank ℝ E = 2*m+1) (k : ℕ) (w : E) :
    ballValue k w = (mass (Cross m) k * exp (-(I*‖w‖))) * evenPart (m+k) (2*I*‖w‖) := by
  obtain ⟨U,hu⟩ := rotate hd w
  rw [ball_axis k w U hu,evenPart,moment,intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo,← integral_indicator measurableSet_Ioo,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [section_weight]
  by_cases hs : s ∈ Set.Ioo (-1:ℝ) 1
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs,phase_split,weight]
    push_cast
    ring
  · rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem hs,ofReal_zero,zero_mul,mul_zero]

theorem ball_test (hd : Module.finrank ℝ E = 2*m+1) (k : ℕ) (w : E) :
    ballValue k w = 0 ↔ evenPart (m+k) (2*I*‖w‖) = 0 := by
  rw [ball_slice hd k w,mul_eq_zero_iff_left]
  exact mul_ne_zero (ofReal_ne_zero.mpr (mass_pos k).ne') (exp_ne_zero _)

end MathLab.Waves

