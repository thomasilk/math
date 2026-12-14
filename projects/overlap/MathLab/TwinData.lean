module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Complex (exp)
open scoped Classical

abbrev Coeff := algebraicClosure ℚ ℂ

/-- One use of the exponential function in either direction.
A log call records the chosen value, including the branch. -/
structure Call where
  z : ℂ
  forward : Bool

namespace Call

def given (c : Call) : ℂ := if c.forward then c.z else exp c.z
def answer (c : Call) : ℂ := if c.forward then exp c.z else c.z

end Call

/-- A finite chain of affine exponential steps. Every seed and every
multiplier is a nonzero algebraic number. -/
inductive Branch
  | start (t : Coeffˣ)
  | step (parent : Branch) (a : Coeffˣ) (b : Coeff)

namespace Branch

def value : Branch → ℂ
  | .start t => ((t : Coeff) : ℂ)
  | .step p a b => ((a : Coeff) : ℂ) * exp p.value + (b : ℂ)

/-- None indexes the constant term 1. Each history labels one
exponential output. These are formal labels, with no analytic comparison. -/
abbrev Weight := Option Branch →₀ Coeff

def weight : Branch → Weight
  | .start t => Finsupp.single none (t : Coeff)
  | .step p a b => Finsupp.single (some p) (a : Coeff) + Finsupp.single none b

def restricted (p : Branch) (a : Coeffˣ) : Weight :=
  Finsupp.single (some p) (a : Coeff)

end Branch
end MathLab.Towers
