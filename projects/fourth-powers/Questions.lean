import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
The statements here depend only on Mathlib. The natural-number weights
are arbitrary and nonnegative. They can have zeros and need no upper bound.
The scale argument and logarithms are real.
-/
noncomputable section
namespace Questions
open Real Filter Finset

/-- At each positive scale, any truncation past its floor gives the same sum. -/
def Smoothed (R : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ (f : ℕ → ℝ) (C : ℝ), (∀ n, 0 ≤ f n) ∧
    ∀ (A : ℕ) (z : ℝ), 0 < z → ⌊z⌋₊ ≤ A →
      R z = ∑ n ∈ Icc 1 A, f n * (1 / (n : ℝ) - 1 / z)⁺ - α * log z - C

def Cell : Prop :=
  ∀ (R : ℝ → ℝ) (α A β a b z : ℝ), Smoothed R α → 0 ≤ α → 0 ≤ A →
    0 ≤ β → β ≤ 1 → 0 < a → a < b → a ^ 4 ≤ z → z ≤ b ^ 4 →
    R (a ^ 4) ≤ A * (a ^ 4) ^ (β - 1) → R (b ^ 4) ≤ A * (b ^ 4) ^ (β - 1) →
    R z ≤ A * z ^ (β - 1) + 2 * α * (b - a) ^ 2 / √z

def Fourth : Prop :=
  ∀ (R : ℝ → ℝ) (α A β : ℝ) (N : ℕ), Smoothed R α →
    0 ≤ α → 0 ≤ A → 0 ≤ β → β ≤ 1 → 1 ≤ N →
    (∀ n : ℕ, N ≤ n → R ((n : ℝ) ^ 4) ≤ A * ((n : ℝ) ^ 4) ^ (β - 1)) →
    ∀ z : ℝ, (N : ℝ) ^ 4 ≤ z → R z ≤ A * z ^ (β - 1) + 2 * α / √z

def Eventual : Prop :=
  ∀ (R : ℝ → ℝ) (α A β : ℝ), Smoothed R α → 0 ≤ α → 1 / 2 ≤ β → β ≤ 1 →
    (∀ᶠ n : ℕ in atTop, R ((n : ℝ) ^ 4) ≤ A * ((n : ℝ) ^ 4) ^ (β - 1)) →
    ∀ᶠ z : ℝ in atTop, R z ≤ (|A| + 2 * α) * z ^ (β - 1)

def Sharp : Prop :=
  ∃ R : ℝ → ℝ, Smoothed R 1 ∧ (∀ n : ℕ, 1 ≤ n → R ((n : ℝ) ^ 4) = 0) ∧
    ∀ C : ℝ, C < 2 → ∀ X : ℝ, ∃ z, X < z ∧ C < √z * R z

def Mesh : Prop :=
  ∀ u : ℕ → ℝ, 1 ≤ u 0 → StrictMono u → (∀ X : ℝ, ∃ n, X < u n ^ 4) →
   ((∃ C : ℝ, ∀ R : ℝ → ℝ, Smoothed R 1 → (∀ n, R (u n ^ 4) ≤ 0) →
      ∀ z, u 0 ^ 4 ≤ z → √z * R z ≤ C) ↔
    ∃ D : ℝ, ∀ n : ℕ, u (n + 1) - u n ≤ D)

end Questions
