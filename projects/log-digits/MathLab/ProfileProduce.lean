module

public import MathLab.ProfilePivots

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- Realized by one greedy logarithmic reading starting between seed and 2. -/
def GreedyProfile (a : ℕ → ℕ) : Prop :=
  ∃ t : ℝ, seed ≤ t ∧ t ≤ 2 ∧ ∀ n, At (orbit t n:ℂ) (a n)

theorem odd_orbit (hd : Discrepancy) (ht : seed ≤ t) (h : At (t:ℂ) (2*j+1)) (n : ℕ) :
    At (orbit t n:ℂ) (2*(j+n)+1) := by
  induction n with
  | zero => exact h
  | succ n ih => exact upwards hd ((fits_greedy ht).edges n) ih

end MathLab.ElPaths.Levels
