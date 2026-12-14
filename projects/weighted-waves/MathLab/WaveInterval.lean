module

public import MathLab.WaveRatio
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The one-dimensional slice. We shift the phase so its values
at the endpoints are 1 and exp x. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open MeasureTheory

def phase (x : ℂ) (s : ℝ) : ℂ := exp ((1+(s:ℂ))*(x/2))
def weight (n : ℕ) (s : ℝ) : ℂ := (1-(s:ℂ)^2)^n
def moment (x : ℂ) (g : ℝ → ℂ) := ∫ s in (-1:ℝ)..1, g s * phase x s
def evenPart (n : ℕ) (x : ℂ) := moment x (weight n)
def oddPart (n : ℕ) (x : ℂ) := moment x (fun s => s * weight n s)

theorem real_deriv (s : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s := by
  have h := ofRealCLM.hasDerivAt (x := s)
  rw [ofRealCLM_apply,ofReal_one] at h
  exact h

theorem phase_deriv (x : ℂ) (s : ℝ) :
    HasDerivAt (phase x) (phase x s * (x/2)) s := by
  have he := (((real_deriv s).const_add (1:ℂ)).mul_const (x/2)).cexp
  rw [one_mul] at he
  exact he

theorem weight_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (weight (n+1)) ((-2*(n+1 : ℂ))*(s*weight n s)) s := by
  have he := (((real_deriv s).pow 2).const_sub (1:ℂ)).pow (n+1)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,pow_one,
    Nat.reduceSub,mul_one,Pi.pow_apply] at he
  unfold weight
  convert he using 1
  ring

theorem odd_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => t * weight (n+1) t)
      ((2*n+3 : ℂ)*weight (n+1) s - (2*(n+1) : ℂ)*weight n s) s := by
  have he := (real_deriv s).fun_mul (weight_deriv n s)
  convert he using 1
  unfold weight
  rw [pow_succ]
  ring

theorem phase_cont (x : ℂ) : Continuous (phase x) :=
  continuous_iff_continuousAt.mpr fun s => (phase_deriv x s).continuousAt

theorem weight_cont (n : ℕ) : Continuous (weight n) := by
  unfold weight
  fun_prop

theorem moment_parts (x : ℂ) {g g' : ℝ → ℂ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hc : Continuous g') :
    x * moment x g = 2*(g 1 * exp x - g (-1)) - 2*moment x g' := by
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-1:ℝ)) (b := 1) (fun s _ => hg s) (fun s _ => phase_deriv x s)
    (hc.intervalIntegrable _ _) (((phase_cont x).mul continuous_const).intervalIntegrable _ _)
  have he : phase x 1 = exp x := by unfold phase; norm_num; congr 1;ring
  have h₀ : phase x (-1) = 1 := by simp [phase]
  simp only [← mul_assoc,intervalIntegral.integral_mul_const,he,h₀,mul_one] at hi
  unfold moment
  linear_combination 2*hi

end MathLab.Waves

