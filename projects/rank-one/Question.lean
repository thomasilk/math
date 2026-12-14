import Mathlib

/-!
Statement only. No imports from the proposed proof.
A. Tcaciuc, On quasinilpotent operators and the invariant subspace problem,
arXiv:1805.03277v2, Question 1, page 10.
-/
namespace Question
open Module

abbrev L2 : Type := ↥(lp (fun _ : ℕ => ℂ) 2)

/-- Can some rank-one addition keep the spectral radius zero? -/
def universal : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
    ¬FiniteDimensional ℂ X → ∀ T : X →L[ℂ] X, spectralRadius ℂ T = 0 →
    ∃ F : X →L[ℂ] X, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
      spectralRadius ℂ (T + F) = 0

/-- The stronger concrete conclusion on the complex Hilbert space ℓ². -/
def counterexample : Prop :=
  ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
    (∀ M : Submodule ℂ L2, IsClosed (M : Set L2) →
      (∀ v ∈ M, T v ∈ M) → M = ⊥ ∨ M = ⊤) ∧
    ∀ F : L2 →L[ℂ] L2, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 →
      spectralRadius ℂ (T + F) ≠ 0 ∧
      {c : ℂ | c ≠ 0 ∧ ∃ y : L2, y ≠ 0 ∧ (T + F) y = c • y}.Infinite
end Question
