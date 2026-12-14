import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Seven statements using Mathlib alone. The group is arbitrary. No input
from automorphic forms or any conjecture of number theory is used.
-/
noncomputable section
namespace Questions
open LinearMap Module
open scoped InnerProductSpace

section
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype ι]

def tr (X : Module.End ℂ E) := (LinearMap.trace ℂ E X).re

def mean (p : ι → ℝ) (X : ι → Module.End ℂ E) : Module.End ℂ E :=
  ∑ i, p i • X i

def missed (p : ι → ℝ) (X : ι → Module.End ℂ E) (V : Submodule ℂ E) : ℕ → ℝ
  | 0 => finrank ℂ V
  | t+1 => ∑ i, p i * missed p X (V ⊓ LinearMap.ker (X i)) t
end

def Residual : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (p : ι → ℝ) (X : ι → Module.End ℂ E),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, (1-X i).IsPositive) →
    ∀ (V : Submodule ℂ E) (t : ℕ),
      missed p X V t ≤ tr (V.starProjection.toLinearMap * (1-mean p X)^t)

def Coverage : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (p : ι → ℝ) (X : ι → Module.End ℂ E),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, (X i).IsPositive) →
    (∀ i, (1-X i).IsPositive) → 0 < tr (mean p X) → 0 < tr ((mean p X)^2) →
    ∀ t : ℕ, let a := tr (mean p X)
             let b := tr ((mean p X)^2)
             a^2/b * (1 - (1-b/a)^t) ≤ (finrank ℂ E : ℝ) - missed p X ⊤ t

def Selection : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (p : ι → ℝ) (X : ι → Module.End ℂ E),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, (X i).IsPositive) →
    (∀ i, (1-X i).IsPositive) → 0 < tr (mean p X) → 0 < tr ((mean p X)^2) →
    ∀ t : ℕ, let a := tr (mean p X)
             let b := tr ((mean p X)^2)
             ∃ s : Finset ι, s.card ≤ t ∧
               a^2/b * (1 - (1-b/a)^t) ≤ (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (X i)) : ℝ)

section
variable {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

def hs2 (C : S →ₗ[ℂ] T) : ℝ := (LinearMap.trace ℂ T (C ∘ₗ C.adjoint)).re

def near (C : S →ₗ[ℂ] T) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℂ S,
    (finrank ℂ U : ℝ) - ε * finrank ℂ S ≤ hs2 (C ∘ₗ U.starProjection.toLinearMap)
end

def Translations : Prop :=
  ∀ (S T Γ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group Γ] [Fintype Γ] (ρ : Γ →* Module.End ℂ T) (P : Module.End ℂ T) (B : S →ₗ[ℂ] T),
    (∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) →
    P.IsSymmetricProjection → (∀ s, Commute P (ρ s)) →
    ∀ (D ε : ℝ) (t : ℕ), 0 < D → 0 < (finrank ℂ S : ℝ) → 0 ≤ ε → 3 * ε ≤ 1 →
    near (P ∘ₗ B) ε →
    D * (∑ s : Γ, hs2 (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*((1+ε)*(finrank ℂ S : ℝ)^2) →
    ∃ s : Finset Γ, s.card ≤ t ∧
      (1-3*ε)*(1-(1-min 1 ((finrank ℂ S : ℝ)/D))^t)*D ≤
        (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (P ∘ₗ ρ i ∘ₗ B)) : ℝ)

def Fill : Prop :=
  ∀ (S T Γ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group Γ] [Fintype Γ] (ρ : Γ →* Module.End ℂ T) (P : Module.End ℂ T) (B : S →ₗ[ℂ] T),
    (∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) →
    P.IsSymmetricProjection → (∀ s, Commute P (ρ s)) →
    ∀ (b : ℝ) (R : Submodule ℂ S), 2 ≤ b → 0 < (finrank ℂ (LinearMap.range P) : ℝ) →
    0 < (finrank ℂ S : ℝ) → (finrank ℂ S : ℝ) - finrank ℂ R ≤ (b^8)⁻¹ * finrank ℂ S →
    near (P ∘ₗ B) (8*b^2)⁻¹ →
    (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, hs2 (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*((1+(8*b^2)⁻¹)*(finrank ℂ S : ℝ)^2) →
    ∃ s : Finset Γ,
      (s.card : ℝ) * finrank ℂ S ≤ finrank ℂ (LinearMap.range P) * Real.log (1+2*b^2) ∧
      (1 - 7/(8*b^2)) * finrank ℂ (LinearMap.range P) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ)

/-- A genuine group example that defeats budget factor C at loss
coefficient K. Here N = b², the projection is the identity, and all
of the source is allowed. -/
def Counter (N : ℕ) (C K : ℝ) : Prop :=
  ∃ (G S T : Type) (_ : Group G) (_ : Fintype G)
    (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (_ : FiniteDimensional ℂ S)
    (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℂ T) (_ : FiniteDimensional ℂ T)
    (ρ : G →* Module.End ℂ T) (B : S →ₗ[ℂ] T),
    (∀ (s : G) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    0 < (finrank ℂ T : ℝ) ∧ 0 < (finrank ℂ S : ℝ) ∧
    near B (8*(N:ℝ))⁻¹ ∧
    (finrank ℂ T : ℝ) * (∑ s : G, hs2 (B.adjoint ∘ₗ ρ s ∘ₗ B)) =
      (Fintype.card G : ℝ)*((1+(8*(N:ℝ))⁻¹)*(finrank ℂ S : ℝ)^2) ∧
    ∀ L : Finset G,
      (L.card : ℝ)*finrank ℂ S ≤ C * finrank ℂ T * Real.log (1+2*(N:ℝ)) →
      (finrank ℂ ↥(⨆ i ∈ L, LinearMap.range (ρ i ∘ₗ B)) : ℝ) <
        (1 - K/N) * finrank ℂ T

open Filter

def OptimalLoss : Prop :=
  ∀ K : ℝ, K < 7/8 → ∀ᶠ N in atTop, Counter N 1 K

def OptimalBudget : Prop :=
  ∀ C K : ℝ, C < 1 → ∀ᶠ N in atTop, Counter N C K

end Questions

