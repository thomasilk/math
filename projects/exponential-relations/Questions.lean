module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

noncomputable section
namespace Questions
open Complex

/-!
These propositions require only Mathlib. They specify the fields, the two
independence tests, and an infinite example without importing any proof files.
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

def Envelope (A : IntermediateField ℚ ℂ) : Prop := ∀ u : ℂ, u ∈ A ↔ controlled u

def FieldExists : Prop :=
  ∃! A : IntermediateField ℚ ℂ, Envelope A ∧ (∀ x : ℂ, IsAlgebraic A x → x ∈ A) ∧
    (∀ x : ℂ, exp x ∈ A → x ∈ A)

def LogTest : Prop :=
  Discrepancy → ∀ {ι : Type} (z : ι → ℂ), (∀ i, controlled (exp (z i))) →
    (AlgebraicIndependent F z ↔ ∀ (T : Finset ι) (m : ι → ℤ),
      exp (∑ i ∈ T, m i • z i) ∈ F → ∀ j ∈ T, m j = 0)

def ExpTest : Prop :=
  Discrepancy → ∀ (A : IntermediateField ℚ ℂ), Envelope A →
    ∀ {ι : Type} (z : ι → ℂ), (∀ i, z i ∈ A) →
      (AlgebraicIndependent A (exp ∘ z) ↔ ∀ (T : Finset ι) (m : ι → ℤ),
        exp (∑ i ∈ T, m i • z i) ∈ A → ∀ j ∈ T, m j = 0)

def Recovery : Prop :=
  Discrepancy → ∀ x : ℂ, x ∈ F ↔ controlled (exp x) ∧ controlled (exp (x^2))

open MvPolynomial in
def AllLogRelations : Prop :=
  Discrepancy → ∀ {ι : Type} (z : ι → ℂ), (∀ i, controlled (exp (z i))) →
    RingHom.ker (aeval (R := F) z) = Ideal.span
      {p | p ∈ Submodule.span ℚ (Set.range X ∪ Set.range C) ∧ aeval z p = 0}

open MvPolynomial in
def AllExpRelations : Prop :=
  Discrepancy → ∀ (A : IntermediateField ℚ ℂ), Envelope A →
    ∀ {ι : Type} (z : ι → ℂ), (∀ i, z i ∈ A) →
      LinearMap.ker (aeval (R := A) (exp ∘ z)).toLinearMap = Submodule.span A
        {p | ∃ (m n : ι →₀ ℕ) (u : A), p = monomial m 1 - monomial n u ∧ aeval (exp ∘ z) p = 0}

def Lines : Prop :=
  Discrepancy → ∀ {ι : Type} (z : ι → ℂ),
    (∀ i, exp (z i) ∈ Submodule.span F {u : ℂ | controlled (exp u)}) →
      (AlgebraicIndependent F z ↔ (∀ i, exp (z i) ∉ F) ∧
        ∀ i j, i ≠ j → exp (z i) / exp (z j) ∉ F)

/-- The reference point is specified by a unique positive real solution. -/
def Start : Prop := ∃! t : ℝ, 0 < t ∧ Real.exp t = t + 2

def values (t : ℝ) : List ℕ → ℝ
  | [] => t
  | n :: w => Real.log (values t w + (2 * (n : ℝ) + 1))

def atWord (t : ℝ) (w : List ℕ) : ℂ := values t w

def Tree : Prop :=
  Discrepancy → ∀ t : ℝ, 0 < t → Real.exp t = t + 2 → AlgebraicIndependent F (atWord t)

/-- The first set of new inputs excludes constants and linear monomials. -/
abbrev First := {m : List ℕ →₀ ℕ // 2 ≤ m.degree}

/-- Subsequent heights use arbitrary nonempty products at the last height. -/
def Level : ℕ → Type
  | 0 => First
  | n+1 => {m : Level n →₀ ℕ // m ≠ 0}

def upper (t : ℝ) : ∀ n : ℕ, Level n → ℂ
  | 0 => fun m => exp (m.val.prod (fun w k => atWord t w ^ k))
  | n+1 => fun m => exp (m.val.prod (fun i k => upper t n i ^ k))

def allUpper (t : ℝ) (i : Σ n, Level n) := upper t i.1 i.2

def AllHeights : Prop :=
  Discrepancy → ∀ t : ℝ, 0 < t → Real.exp t = t + 2 →
    AlgebraicIndependent F (Sum.elim (allUpper t) (atWord t))

end Questions

