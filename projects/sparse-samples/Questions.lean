import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
A sampling problem using Mathlib only. Its data are powers p i, coefficients
c i and a real function R. The explicit formula with a controlled error and
the continuous one-sided detection theorem are hypotheses. No theorem about
Dirichlet L-functions, the Riemann hypothesis or prime counts is imported.
-/
noncomputable section
namespace Questions
open Filter Real Topology

def mainTerm (p c : ℕ → ℂ) (x : ℝ) : ℝ :=
  (∑' i, c i * Complex.exp ((log x : ℂ) * (p i - 1))).re

def Approximation (R : ℝ → ℝ) (p c : ℕ → ℂ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧
    ∀ᶠ x : ℝ in atTop, |R x - mainTerm p c x| ≤ E * x ^ ((1 : ℝ) / 2 - 1)

def Net (S : Set ℝ) (η K : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ y ∈ S, x ≤ y ∧ log y - log x ≤ K * x ^ (-η)

def Upper (R : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x : ℝ in atTop, R x ≤ A * x ^ (β - 1)

def Observed (R : ℝ → ℝ) (S : Set ℝ) (β : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x : ℝ in atTop, x ∈ S → R x ≤ A * x ^ (β - 1)

/-- This assumption is the one-sided analytic input. It applies to all
large real scales, before the sampling argument starts. -/
def Detection (R : ℝ → ℝ) (p : ℕ → ℂ) (β : ℝ) : Prop :=
  ∀ b : ℝ, β < b → b < 1 → Upper R b → ∀ i, (p i).re ≤ b

def Transfer : Prop :=
  ∀ (R : ℝ → ℝ) (p c : ℕ → ℂ) (S : Set ℝ) (B β b η K : ℝ),
    Summable (fun i => ‖c i‖) → Summable (fun i => ‖c i‖ * √‖p i - 1‖) →
    Approximation R p c → (∀ i, (p i).re ≤ B) → B ≤ 1 →
    0 ≤ K → Net S η K → 1 / 2 ≤ β → β ≤ 1 → Observed R S β →
    β ≤ b → B - η / 2 ≤ b → Upper R b

def Samples : Prop :=
  ∀ (R : ℝ → ℝ) (p c : ℕ → ℂ) (S : Set ℝ) (β η K : ℝ),
    Summable (fun i => ‖c i‖) → Summable (fun i => ‖c i‖ * √‖p i - 1‖) →
    Approximation R p c → (∀ i, (p i).re ≤ 1) → 0 < η → 0 ≤ K → Net S η K →
    1 / 2 ≤ β → β ≤ 1 → Detection R p β →
    (Observed R S β ↔ ∀ i, (p i).re ≤ β)

def Powers : Prop :=
  ∀ (R : ℝ → ℝ) (p c : ℕ → ℂ) (β : ℝ) (d : ℕ),
    Summable (fun i => ‖c i‖) → Summable (fun i => ‖c i‖ * √‖p i - 1‖) →
    Approximation R p c → (∀ i, (p i).re ≤ 1) →
    1 / 2 ≤ β → β ≤ 1 → Detection R p β → 0 < d →
    ((∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, R ((n : ℝ) ^ d) ≤ A * ((n : ℝ) ^ d) ^ (β - 1)) ↔
      ∀ i, (p i).re ≤ β)

/-- Eventual upper bounds and witnesses beyond every cutoff specify
the real limsup along S. -/
def Critical : Prop :=
  ∀ (R : ℝ → ℝ) (p : ℕ → ℂ) (a : ℕ → ℝ) (S : Set ℝ) (η K : ℝ),
    (∀ i, (p i).re = 1 / 2) → (∀ i, 0 ≤ a i) → Summable a → 0 < η → Net S η K →
    Tendsto (fun x => √x * (R x - mainTerm p (fun i => (a i : ℂ)) x)) atTop (𝓝 0) →
    (∀ ε > (0 : ℝ), ∀ᶠ z : ℝ in atTop, z ∈ S → √z * R z ≤ (∑' i, a i) + ε) ∧
    ∀ ε > (0 : ℝ), ∀ X : ℝ, ∃ z ∈ S, X < z ∧ (∑' i, a i) - ε < √z * R z

def OffLine : Prop :=
  ∀ (R : ℝ → ℝ) (p c : ℕ → ℂ) (S : Set ℝ) (η K : ℝ),
    Summable (fun i => ‖c i‖) → Summable (fun i => ‖c i‖ * √‖p i - 1‖) →
    Approximation R p c → (∀ i, (p i).re ≤ 1) → 0 < η → 0 ≤ K → Net S η K →
    Detection R p (1 / 2) → (∃ i, 1 / 2 < (p i).re) →
    ∀ A X : ℝ, ∃ z ∈ S, X < z ∧ A < √z * R z

end Questions
