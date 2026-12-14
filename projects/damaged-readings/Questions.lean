module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace Questions
open Polynomial Module Finset
open scoped Classical

/-!
A self-contained formulation using only Mathlib. There are two ways
to price a prescribed subspace P at a given point y. The first searches
through rational motions with that value. The second uses only the span
of individually affordable vectors inside P at each integer budget.
-/

abbrev Space (K I : Type) [Field K] := Submodule K (I → K)
abbrev Path (K I : Type) [Field K] := I → K[X]

variable {K I : Type} [Field K] [Fintype I]

def readAt (y : K) (f : Path K I) : I → K := fun i => (f i).eval y

def bounded (f : Path K I) (d : ℤ) : Prop :=
  ∀ i, f i = 0 ∨ ((f i).natDegree:ℤ) ≤ d

def allowed (S : Finset K) (W : K → Space K I) (d : ℕ) (f : Path K I) : Prop :=
  bounded f ((d:ℤ) - (S.filter fun a => readAt a f ∉ W a).card)

/-- The generators themselves must be in P. -/
def visible (S : Finset K) (W : K → Space K I) (y : K) (P : Space K I) (d : ℕ) :=
  Submodule.span K {v | v ∈ P ∧ ∃ f, allowed S W d f ∧ readAt y f = v}

def bill (S : Finset K) (W : K → Space K I) (y : K) (P : Space K I) :=
  ∑ d ∈ range S.card, (finrank K P - finrank K (visible S W y P d))

/-- A model is a saturated polynomial submodule. Intersecting a subspace
over K(X) with polynomial vectors gives one, and conversely. -/
def closed (A : Submodule K (Path K I)) : Prop :=
  ∀ p : K[X], p ≠ 0 → ∀ f : Path K I, (fun i => p * f i) ∈ A ↔ f ∈ A

def value (A : Submodule K (Path K I)) (a : K) :=
  Submodule.span K {v | ∃ f ∈ A, readAt a f = v}

def sections (A : Submodule K (Path K I)) (d : ℤ) :=
  Submodule.span K {f | f ∈ A ∧ bounded f d}

def loss (S : Finset K) (W : K → Space K I) (A : Submodule K (Path K I)) :=
  ∑ a ∈ S, (finrank K (value A a) - finrank K (value A a ⊓ W a : Space K I))

/-- Bound the missing polynomial coefficients at all degrees, adding the
number of absent directions at each sample. -/
def possible (S : Finset K) (W : K → Space K I) (y : K) (P : Space K I) (c : ℕ) : Prop :=
  ∃ A : Submodule K (Path K I), closed A ∧ value A y = P ∧
    ∀ d : ℤ, (finrank K P:ℤ)*(d+1) - finrank K (sections A d) + loss S W A ≤ (c:ℤ)

def ExactCost : Prop :=
  ∀ (K I : Type) [Field K] [Fintype I] (S : Finset K) (W : K → Space K I)
    (y : K) (P : Space K I) (c : ℕ), possible S W y P c ↔ bill S W y P ≤ c

/-- One two-dimensional example separates the prediction at the first
sample site from that at an unobserved site, for the same target. -/
def PointMatters : Prop :=
  ∃ (S : Finset ℚ) (W : ℚ → Space ℚ (Fin 2)) (P : Space ℚ (Fin 2)),
    S = {0,1} ∧ finrank ℚ P = 1 ∧ bill S W 0 P = 2 ∧ bill S W 2 P = 1

end Questions

