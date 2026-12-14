import Mathlib

/-!
Statement only. No imports from the proposed proof.

Using the notation of arXiv:2612.04103v2, §6, take the lower limit
in (6.4) in the extended nonnegative reals. In particular we allow
the upper limit to be infinite. The statement of the perturbation
criterion uses the spectral radius on both sides, as in that paper.
-/
noncomputable section
namespace Questions
open Filter Polynomial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def tau (T : X →L[ℂ] X) : ENNReal :=
  liminf (fun n : ℕ => ENNReal.ofReal ((n:ℝ) * ‖T^n‖ ^ (1 / (n:ℝ)))) atTop

def phi (T : X →L[ℂ] X) (x : X) (ξ : X →L[ℂ] ℂ) (z : ℂ) : ℂ :=
  z * ξ (Ring.inverse (1 - z • T) x)

def K (T F : X →L[ℂ] X) : Set ℂ :=
  {α : ℂ | spectralRadius ℂ (T + α • F) ≤ spectralRadius ℂ T}

def finiteValue (T : X →L[ℂ] X) : Prop :=
  tau T ≠ ⊤ → spectralRadius ℂ T = 0 ∧
  ∀ (x : X) (ξ : X →L[ℂ] ℂ) (c : ℂ), {z | phi T x ξ z = c}.Finite →
    ∃ (P : ℂ[X]) (a : ℂ), P ≠ 0 ∧ Real.exp 1 * ‖a‖ ≤ (tau T).toReal ∧
      ∀ z, phi T x ξ z - c = P.eval z * Complex.exp (a*z)

def twoPoint (T : X →L[ℂ] X) : Prop :=
  tau T ≠ ⊤ → ∀ (x : X) (ξ : X →L[ℂ] ℂ) (α : ℂ), α ≠ 0 →
    (K T (ξ.smulRight x) = {0,α} ↔
      ∃ a : ℂ, a ≠ 0 ∧ Real.exp 1 * ‖a‖ ≤ (tau T).toReal ∧
        ∀ z, phi T x ξ z = α⁻¹ * (1 - Complex.exp (a*z)))

def zeroCase (T : X →L[ℂ] X) : Prop :=
  tau T = 0 → spectralRadius ℂ T = 0 ∧
  (∀ F : X →L[ℂ] X, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 →
    K T F = {0} ∨ K T F = Set.univ) ∧
  (∀ (x : X) (ξ : X →L[ℂ] ℂ),
    (∃ P : ℂ[X], ∀ z, phi T x ξ z = P.eval z) ∨
    (∀ c : ℂ, {z | phi T x ξ z = c}.Infinite))

def noMiddleCorollary (T : X →L[ℂ] X) : Prop :=
  tau T = 0 → ¬FiniteDimensional ℂ X →
    (∀ M : Submodule ℂ X, IsClosed (M : Set X) →
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) →
    ∀ F : X →L[ℂ] X, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 →
      spectralRadius ℂ (T + F) ≠ 0 ∧
      {c : ℂ | c ≠ 0 ∧ ∃ y : X, y ≠ 0 ∧ (T + F) y = c • y}.Infinite
end Questions
