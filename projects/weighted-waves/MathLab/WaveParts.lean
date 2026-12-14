module

public import MathLab.WaveInterval

/-! Integration by parts for the even and odd slices. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open MeasureTheory

variable (x A B : ℂ) (g g' : ℝ → ℂ)

theorem moment_mul : moment x (fun s => A*g s) = A*moment x g := by
  simp only [moment,mul_assoc,intervalIntegral.integral_const_mul]

theorem moment_sub (hg : Continuous g) (hg' : Continuous g') :
    moment x (fun s => A*g s - B*g' s) = A*moment x g - B*moment x g' := by
  rw [← moment_mul,← moment_mul]
  simp only [moment,sub_mul]
  exact intervalIntegral.integral_sub
    (((continuous_const.mul hg).mul (phase_cont x)).intervalIntegrable _ _)
    (((continuous_const.mul hg').mul (phase_cont x)).intervalIntegrable _ _)

theorem weight_zero : weight 0 = fun _ => 1 := by ext; simp [weight]

theorem even_zero : x * evenPart 0 x = 2*(exp x - 1) := by
  have hh := moment_parts x (g := fun _ => 1) (g' := fun _ => 0)
    (fun s => hasDerivAt_const s (1:ℂ)) continuous_const
  simpa [evenPart,weight_zero,moment] using hh

theorem odd_zero : x * oddPart 0 x = 2*(exp x + 1) - 2*evenPart 0 x := by
  have hh := moment_parts x (g := fun s => s) (g' := fun _ => 1) real_deriv continuous_const
  simpa [oddPart,evenPart,weight_zero] using hh

theorem weight_end (n : ℕ) : weight (n+1) 1 = 0 ∧ weight (n+1) (-1) = 0 := by
  simp [weight,zero_pow]

theorem even_next (n : ℕ) :
    x*evenPart (n+1) x = 4*((n:ℂ)+1)*oddPart n x := by
  have hc : Continuous (fun s : ℝ => (-2*(n+1 : ℂ))*(s*weight n s)) :=
    continuous_const.mul (continuous_ofReal.mul (weight_cont n))
  have he := moment_parts x (weight_deriv n) hc
  rw [(weight_end n).1,(weight_end n).2,moment_mul] at he
  unfold evenPart oddPart
  linear_combination he

theorem odd_next (n : ℕ) :
    x*oddPart (n+1) x = 4*((n:ℂ)+1)*evenPart n x - (4*n+6)*evenPart (n+1) x := by
  have hc : Continuous (fun s => ((2*n+3 : ℂ)*weight (n+1) s - (2*(n+1) : ℂ)*weight n s)) :=
    (continuous_const.mul (weight_cont _)).sub (continuous_const.mul (weight_cont _))
  have he := moment_parts x (odd_deriv n) hc
  rw [(weight_end n).1,(weight_end n).2,moment_sub _ _ _ _ _ (weight_cont _) (weight_cont _)] at he
  unfold evenPart oddPart
  linear_combination he

end MathLab.Waves

