module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

noncomputable section
namespace OutsideQuestions
open Complex

/-!
These propositions use Mathlib alone. They record every coefficient condition,
the ground field, the normalization of the equations and the selected real roots.
-/

/-- An additive map may be prescribed as the discrepancy of a field derivation. -/
def Discrepancy : Prop :=
  ∀ f : ℂ →+ ℂ, ∃ d : Derivation ℚ ℂ ℂ, ∀ z : ℂ, d z - d (exp z) / exp z = f z

/-- The smallest relatively algebraically closed field stable under exp
and every choice of logarithm. -/
def F : IntermediateField ℚ ℂ :=
  sInf {K | (∀ x : ℂ, IsAlgebraic K x → x ∈ K) ∧ (∀ x : ℂ, x ∈ K ↔ exp x ∈ K)}

def fieldOf (s : Set ℂ) := IntermediateField.adjoin ℚ ((F : Set ℂ) ∪ s)

/-- Membership in the larger field by a finite witness. -/
def controlled (u : ℂ) : Prop :=
  ∃ s : Set ℂ, s.Finite ∧ (∀ x ∈ s, IsAlgebraic (fieldOf s) (exp x)) ∧
    IsAlgebraic (fieldOf s) u


/-- Close all the controlled numbers under algebraic equations,
exponentials and all logarithms. -/
def L : IntermediateField ℚ ℂ :=
  sInf {K | (∀ x : ℂ, controlled x → x ∈ K) ∧
    (∀ x : ℂ, IsAlgebraic K x → x ∈ K) ∧ (∀ x : ℂ, x ∈ K ↔ exp x ∈ K)}

open Polynomial in
def Equation (t a b : ℂ) (P : ℂ[X]) : Prop :=
  t ≠ 0 ∧ IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b ∧ a ≠ 0 ∧ b ≠ 0 ∧
  (∀ n, IsAlgebraic ℚ (P.coeff n)) ∧ 2 ≤ P.natDegree ∧ P.coeff 1 = 0 ∧
  a * exp t + b * exp (P.eval t) = 1

def Solutions : Set ℂ := {t | ∃ a b P, Equation t a b P}

/-- The full family has two entries per distinct solution. -/
def Family : Prop := Discrepancy →
  AlgebraicIndependent L (fun i : Solutions × Bool =>
    if i.2 then i.1.val else exp i.1.val)

/-- In fact the solution determines its equation. -/
def Unique : Prop := Discrepancy → ∀ t a b c d P Q,
  Equation t a b P → Equation t c d Q → a = c ∧ b = d ∧ P = Q

/-- The concrete example. -/
def Three : Prop := Discrepancy → ∀ x : ℝ,
  0 < x → Real.exp x + Real.exp (x^2) = 3 →
  AlgebraicIndependent L (fun b : Bool => if b then (x : ℂ) else exp (x : ℂ))

def Existence : Prop := ∀ (n : ℕ) (c : ℝ), 2 ≤ n → 2 < c →
  ∃! x : ℝ, 0 < x ∧ Real.exp x + Real.exp (x^n) = c

/-- The array is allowed to repeat addresses. Independence detects exactly
when each address occurs at most once. -/
def Array : Prop := Discrepancy →
  ∀ {ι : Type} (x : ι → ℝ) (n : ι → ℕ) (c : ι → ℝ),
    (∀ i, 0 < x i) → (∀ i, 2 ≤ n i) → (∀ i, 2 < c i) →
    (∀ i, IsAlgebraic ℚ (c i : ℂ)) →
    (∀ i, Real.exp (x i) + Real.exp ((x i)^(n i)) = c i) →
    (AlgebraicIndependent L (fun j : ι × Bool =>
      if j.2 then (x j.1 : ℂ) else exp (x j.1 : ℂ)) ↔
    Function.Injective (fun i => (n i,c i)))

def Dense : Prop := ∀ (n : ℕ) (u v : ℝ), 2 ≤ n → 0 ≤ u → u < v →
  ∃ x c : ℝ, u < x ∧ x < v ∧ 2 < c ∧ IsAlgebraic ℚ (c : ℂ) ∧
    Real.exp x + Real.exp (x^n) = c

open Filter Topology in
def Limit : Prop := ∀ x : ℕ → ℝ,
  (∀ n, 0 < x n ∧ Real.exp (x n) + Real.exp ((x n)^(n+2)) = 3) →
  StrictMono x ∧ Tendsto x atTop (𝓝 (Real.log 2))

end OutsideQuestions
