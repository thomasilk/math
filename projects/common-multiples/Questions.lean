import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
A criterion for the Riemann hypothesis using only whole numbers.
The statement imports only Mathlib. All products include both endpoints.
-/
namespace Questions

def product (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc n (2 * n), Nat.lcmUpto (n ^ 3 / j)

def Greater (n : ℕ) : Prop :=
  2 ^ (n ^ 3) < product n

def Every : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 4 ≤ n → Greater n

def Eventually : Prop :=
  RiemannHypothesis ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Greater n

def Cutoff : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 4 → product n < 2 ^ (n ^ 3)

end Questions


namespace Questions

/-- After taking logs, the margin is at least one-sixth of n² bits for n ≥ 5. -/
def Separation : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 5 ≤ n → 2 ^ (6*n^3 + n^2) < product n ^ 6

/-- The unique minimum of the excess bit count per n² is at 4. -/
def Sharp : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 5 ≤ n →
    product 4 ^ (n^2) * 2 ^ (16*n^3) < product n ^ 16 * 2 ^ (64*n^2)

/-- A zero off the line forces arbitrarily large bit swings in both directions. -/
def Swings : Prop :=
  (¬RiemannHypothesis) ↔ ∀ k N : ℕ, ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
    2 ^ (m^3 + k*m^2) < product m ∧ product n * 2 ^ (k*n^2) < 2 ^ (n^3)

end Questions

