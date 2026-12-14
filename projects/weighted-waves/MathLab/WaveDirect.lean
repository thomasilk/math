module

public import MathLab.WaveUnscale

/-! Use the conventional phase exp(its) in the public statements.
The earlier endpoint normalization differs from it by a nonzero constant. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open MeasureTheory

def line (n : ℕ) (r : ℝ) :=
  ∫ s in (-1:ℝ)..1, (↑((1-s^2)^n : ℝ):ℂ) * exp (I*↑(r*s))

theorem line_eq (n : ℕ) (r : ℝ) :
    line n r = exp (-(I*r)) * evenPart n (2*I*r) := by
  rw [line,evenPart,moment,← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [phase_split,weight]
  push_cast
  ring

theorem line_test (n : ℕ) (r : ℝ) :
    line n r = 0 ↔ evenPart n (2*I*r) = 0 := by
  rw [line_eq,mul_eq_zero_iff_left (exp_ne_zero _)]

def positiveZeros : Set ℝ := {r | 0 < r ∧ ∃ n : ℕ, 0 < n ∧ line n r = 0}

theorem mix (hd : Discrepancy) :
    AlgebraicIndependent Liouvillian (fun i : positiveZeros => (i.val:ℂ)) := by
  have hh (i : positiveZeros) : i.val ∈ admissible (2*I) := by
    obtain ⟨hp,n,hn,h⟩ := i.property
    exact ⟨hp,n,hn,slice_root (mul_ne_zero twoI_ne (ofReal_ne_zero.mpr hp.ne'))
      ((line_test n _).mp h)⟩
  let f := fun i : positiveZeros => (⟨i.val,hh i⟩ : admissible (2*I))
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : admissible (2*I) => x.val) h)
  exact (lengths hd).comp f hf

end MathLab.Waves

