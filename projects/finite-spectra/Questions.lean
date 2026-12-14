import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Topology.Order.LiminfLimsup

/-!
Statements only. This file imports Mathlib and defines the tests independently
of the proofs. E is complex. The statements are proved on Banach spaces.
A list is a multiset. The empty list has length zero and product one.
-/
noncomputable section
namespace Questions
open Filter Polynomial
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def change (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) := T + ξ.smulRight x
def rankOne (F : E →L[ℂ] E) : Prop := Module.rank ℂ (LinearMap.range F.toLinearMap) = 1

def level (S : E →L[ℂ] E) (n : ℕ) := LinearMap.ker (S^n).toLinearMap

/-- Exact nonzero spectrum, eigenvalues, and the dimensions of all generalized
eigenspaces. There is only one Jordan chain per nonzero eigenvalue here. -/
def lists (S : E →L[ℂ] E) (L : Multiset ℂ) : Prop :=
  ∀ b : ℂ, b ≠ 0 →
    (b ∈ spectrum ℂ S ↔ b ∈ L) ∧ (Module.End.HasEigenvalue S.toLinearMap b ↔ b ∈ L) ∧
    ∀ n : ℕ, FiniteDimensional ℂ (level (S-b • 1) n) ∧
      Module.finrank ℂ (level (S-b • 1) n) = min n (L.count b)

def keeps (S : E →L[ℂ] E) (V : Submodule ℂ E) : Prop := ∀ w ∈ V, S w ∈ V
def part (V : Submodule ℂ E) : Prop := V ≠ ⊥ ∧ V ≠ ⊤ ∧ IsClosed (V : Set E)

/-- The change of feedback stays inside a finite-dimensional invariant subspace
of the current operator. No subspace or vector is specified in advance. -/
def family (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x v : E) : Prop :=
  ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ v-x ∈ V ∧ keeps (change T ξ x) V

def dies (S : E →L[ℂ] E) (v : E) : Prop := ∃ n : ℕ, (S^n) v = 0

def starts (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x y : E) : Prop :=
  spectralRadius ℂ (change T ξ y) = 0 ∧ dies (change T ξ y) (x-y)

def grows (S : E →L[ℂ] E) (r : ℕ) : Prop :=
  ∀ j < r, ∃ u : E, (S^(j+1)) u = 0 ∧ (S^j) u ≠ 0

def visible (S : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (r : ℕ) : Prop :=
  r = 0 ∨ ∃ u : E, dies S u ∧ ξ ((S^(r-1)) u) ≠ 0

def D (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (z : ℂ) : ℂ :=
  1 - z * ξ (Ring.inverse (1 - z • T) x)

def P (L : Multiset ℂ) : ℂ[X] := (L.map (fun b => 1-C b*X)).prod

def tau (T : E →L[ℂ] E) (m : ℕ) : ENNReal :=
  liminf (fun n : ℕ => ENNReal.ofReal ((n:ℝ) * ‖T^(m*n)‖ ^ (1 / (n:ℝ)))) atTop

def gap (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (L : Multiset ℂ) (j : ℕ) :=
  ξ ((T^j) x) + (P L).coeff (j+1)

/-! All quasinilpotent starting operators. -/
variable (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x y v : E) (L M : Multiset ℂ)

def FiniteLists : Prop :=
  spectralRadius ℂ T = 0 →
  ((spectrum ℂ (change T ξ x)).Finite ↔ ∃ L : Multiset ℂ, 0 ∉ L ∧ lists (change T ξ x) L) ∧
  ((spectrum ℂ (change T ξ x)).Finite ↔ ∃ y, starts T ξ x y)

def RankOneTest (T : E →L[ℂ] E) : Prop :=
  spectralRadius ℂ T = 0 → ¬FiniteDimensional ℂ E →
    ((∃ F : E →L[ℂ] E, rankOne F ∧ (spectrum ℂ (T+F)).Finite) ↔
      ∃ F : E →L[ℂ] E, rankOne F ∧ spectralRadius ℂ (T+F) = 0)

def SameMeasurement : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T →
    ((∃ x, x ≠ 0 ∧ (spectrum ℂ (change T ξ x)).Finite) ↔
      ∃ y, y ≠ 0 ∧ spectralRadius ℂ (change T ξ y) = 0)

def FamilyRule : Prop :=
  starts T ξ x y →
    (family T ξ x v ↔ starts T ξ v y)

def Readings : Prop :=
  spectralRadius ℂ T = 0 → starts T ξ x y → 0 ∉ L →
    (lists (change T ξ x) L ↔
      ∀ j : ℕ, ξ (((change T ξ y)^j) (x-y)) = -(P L).coeff (j+1)) ∧
    (lists (change T ξ x) L → ∀ z, D T ξ x z = D T ξ y z * (P L).eval z)

/-- Natural subtraction gives zero when the desired list is shorter. -/
def Replacement : Prop :=
  spectralRadius ℂ T = 0 → 0 ∉ L → lists (change T ξ x) L → 0 ∉ M →
    ((∃ v, family T ξ x v ∧ lists (change T ξ v) M) ↔
      visible (change T ξ x) ξ (M.card - L.card))

def Shorter : Prop :=
  spectralRadius ℂ T = 0 → 0 ∉ L → lists (change T ξ x) L → 0 ∉ M → M.card ≤ L.card →
    ∃ v, family T ξ x v ∧ lists (change T ξ v) M

def AllChoices : Prop :=
  spectralRadius ℂ T = 0 → 0 ∉ M → family T ξ x v → lists (change T ξ v) M →
    ∀ w, (family T ξ x w ∧ lists (change T ξ w) M) ↔
      dies T (w-v) ∧ ∀ j : ℕ, ξ ((T^j) (w-v)) = 0

def Trace : Prop :=
  spectralRadius ℂ T = 0 → 0 ∉ L → lists (change T ξ x) L →
    0 ∉ M → lists (change T ξ v) M → family T ξ x v → ξ v - ξ x = M.sum - L.sum

/-! Further conclusions when the starting operator is injective. -/
def UniqueStart : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T →
    ((spectrum ℂ (change T ξ x)).Finite ↔ ∃! y, starts T ξ x y)

def UniqueChoice : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T →
    0 ∉ L → lists (change T ξ x) L → 0 ∉ M →
    ((∃ v, family T ξ x v ∧ lists (change T ξ v) M) ↔ grows (change T ξ x) (M.card - L.card)) ∧
    ((∃! v, family T ξ x v ∧ lists (change T ξ v) M) ↔ grows (change T ξ x) (M.card - L.card))

def Accounting : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T → starts T ξ x y →
    0 ∉ L → lists (change T ξ x) L → ∀ n : ℕ,
    (((change T ξ y)^n) (x-y) = 0 ↔ L.card ≤ n) ∧
    FiniteDimensional ℂ (level (change T ξ y) (n+L.card)) ∧
    FiniteDimensional ℂ (level (change T ξ x) n) ∧
    Module.finrank ℂ (level (change T ξ y) (n+L.card)) =
      Module.finrank ℂ (level (change T ξ x) n) + L.card

def SquareZero : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T → x ≠ 0 → ξ ≠ 0 →
    0 ∉ L → lists (change T ξ x) L → 0 ∉ M →
    ((∃ v, family T ξ x v ∧ lists (change T ξ v) M ∧
      rankOne (ξ.smulRight v) ∧ (ξ.smulRight v)^2 = 0) ↔
      grows (change T ξ x) (M.card - L.card) ∧ M.sum = L.sum - ξ x)

def Orbit : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T → starts T ξ x y →
    0 ∉ L → lists (change T ξ x) L → ∀ V : Submodule ℂ E, IsClosed (V : Set E) → keeps T V →
    (x ∈ V ↔ y ∈ V ∧ level (change T ξ y) L.card ≤ V)

def Preservation : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T →
    0 ∉ L → lists (change T ξ x) L → 0 ∉ M → lists (change T ξ v) M →
    family T ξ x v → ∀ V : Submodule ℂ E, IsClosed (V : Set E) → keeps T V →
    (M.card ≤ L.card → keeps (change T ξ x) V → keeps (change T ξ v) V) ∧
    (M.card = L.card → (keeps (change T ξ x) V ↔ keeps (change T ξ v) V))

/-! Bounds when occasional powers are small. -/
def Exponential (m : ℕ) : Prop :=
  0 < m → tau T m ≠ ⊤ → 0 ∉ L → lists (change T ξ x) L →
    (∀ j < m-1, gap T ξ x L j = 0) →
    (∀ z, D T ξ x z = (P L).eval z * Complex.exp (-gap T ξ x L (m-1) * z^m)) ∧
      Real.exp 1 * ‖gap T ξ x L (m-1)‖ ≤ (tau T m).toReal

def shared (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) : Prop :=
  ∃ V : Submodule ℂ E, part V ∧ (∀ w ∈ V, ξ w = 0) ∧ ∀ u, keeps (change T ξ u) V

def Common (m : ℕ) : Prop :=
  0 < m → tau T m = 0 → Function.Injective T → x ≠ 0 → ξ ≠ 0 →
    0 ∉ L → lists (change T ξ x) L → (∀ j < m-1, gap T ξ x L j = 0) → shared T ξ

def TraceTest : Prop :=
  tau T 2 = 0 → Function.Injective T → x ≠ 0 → ξ ≠ 0 →
    0 ∉ L → lists (change T ξ x) L → ξ x = L.sum → shared T ξ

/-! The two examples. The first uses one operator and one measurement on
a fixed Hilbert space, with different starting vectors. The second realizes
all lengths up to k and counts exactly the common subspaces for each length. -/
abbrev Seq := lp (fun _ : ℕ => ℂ) 2
abbrev Pair := WithLp 2 (Seq × Seq)

def AllSizes : Prop :=
  ∃ (A : Pair →L[ℂ] Pair) (f : Pair →L[ℂ] ℂ), spectralRadius ℂ A = 0 ∧
    Function.Injective A ∧ f ≠ 0 ∧
    (∀ k : ℕ, ∃ y, spectralRadius ℂ (change A f y) = 0 ∧
      ∀ L : Multiset ℂ, 0 ∉ L → ((∃ v, starts A f v y ∧ lists (change A f v) L) ↔ L.card ≤ k)) ∧
    (∃ y, spectralRadius ℂ (change A f y) = 0 ∧
      ∀ L : Multiset ℂ, 0 ∉ L → ∃! v, starts A f v y ∧ lists (change A f v) L)

def fullExample (m k : ℕ) (A : E →L[ℂ] E) (f : E →L[ℂ] ℂ) (u : E) : Prop :=
  ¬FiniteDimensional ℂ E ∧ spectralRadius ℂ A = 0 ∧ Function.Injective A ∧ f ≠ 0 ∧
  (∀ w : E, (∀ n : ℕ, f ((A^n) w) = 0) → w = 0) ∧
  tau A m = ENNReal.ofReal (Real.exp 1) ∧ u ≠ 0 ∧ spectralRadius ℂ (change A f u) = 0 ∧
  ∀ L : Multiset ℂ, 0 ∉ L →
    ((∃ v, starts A f v u ∧ lists (change A f v) L) ↔ L.card ≤ k) ∧
    (L.card ≤ k → ∃! v, starts A f v u ∧ lists (change A f v) L) ∧
    ∀ v, starts A f v u → lists (change A f v) L →
      L.card ≤ k ∧ v ≠ 0 ∧ (∀ j < m-1, gap A f v L j = 0) ∧ gap A f v L (m-1) = 1 ∧
      (∀ z, D A f v z = (P L).eval z * Complex.exp (-1*z^m)) ∧
      Nonempty (Fin (k-L.card) ≃ {V : Submodule ℂ E // part V ∧ keeps A V ∧ keeps (change A f v) V})

def Boundary (m k : ℕ) : Prop :=
  0 < m → ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B)
    (_ : CompleteSpace B) (A : B →L[ℂ] B) (f : B →L[ℂ] ℂ) (u : B), fullExample m k A f u

end Questions
