module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

noncomputable section
namespace BlocksQuestions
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


open scoped Classical

/-- One normalized exponential equation. The nonconstant inputs and
coefficients all lie on the same algebraic curve. -/
structure Equation (I : Type) [Fintype I] where
  k : I
  other : ∃ i, i ≠ k
  z : I → ℂ
  a : I → ℂ
  coeff : ∀ i, IsAlgebraic (Algebra.adjoin ℚ ({z k} : Set ℂ)) (a i)
  nz : ∀ i, a i ≠ 0
  curve : ∀ i, IsAlgebraic (Algebra.adjoin ℚ ({z k} : Set ℂ)) (z i)
  directions : ∀ g : I → ℚ, IsAlgebraic ℚ (∑ i, g i • z i) → ∀ i, g i = 0
  total : ∑ i, a i * exp (z i) = 1

def vertices {I : Type} [Fintype I] (p : Equation I) := insert (0 : ℂ) (Set.range p.z)

/-- Replace one output in each row by the designated input. The
resulting family is independent exactly when no two vertex sets
are translates. Both row length and omission may vary by row. -/
def Classification : Prop :=
  ∀ {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)]
    (p : ∀ i, Equation (A i)) (j : ∀ i, A i),
    AlgebraicIndependent L (fun u : Σ i, A i =>
      if u.2 = j u.1 then (p u.1).z (p u.1).k else exp ((p u.1).z u.2)) ↔
    ∀ i k, (∃ w : ℂ, (fun x => x+w) '' vertices (p i) = vertices (p k)) → i = k

def Coefficients : Prop :=
  ∀ {I : Type} [Fintype I] (p : Equation I) (b : I → ℂ),
    (∀ i, IsAlgebraic (Algebra.adjoin L ({p.z p.k} : Set ℂ)) (b i)) →
    (∑ i, b i * exp (p.z i)) = 1 → p.a = b

/-- A nonzero input and positive distinct powers including one. -/
structure Powers (I : Type) [Fintype I] where
  x : ℂ
  hx : x ≠ 0
  k : I
  other : ∃ i, i ≠ k
  e : I → ℕ
  pos : ∀ i, 0 < e i
  one : e k = 1
  inj : Function.Injective e
  a : I → ℂ
  alg : ∀ i, IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) (a i)
  nz : ∀ i, a i ≠ 0
  total : ∑ i, a i * exp (x ^ e i) = 1

def Monomials : Prop :=
  ∀ {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)]
    (p : ∀ i, Powers (A i)) (j : ∀ i, A i),
    AlgebraicIndependent L (fun u : Σ i, A i =>
      if u.2 = j u.1 then (p u.1).x else exp ((p u.1).x ^ (p u.1).e u.2)) ↔
    Function.Injective (fun i => (p i).x)

def Unique : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : Powers I) (q : Powers J), p.x = q.x →
    ∃ σ : I ≃ J, ∀ i, p.e i = q.e (σ i) ∧ p.a i = q.a (σ i)

/-- An affine right hand side and positive real algebraic weights. -/
structure Row (I : Type) [Fintype I] where
  k : I
  other : ∃ i, i ≠ k
  e : I → ℕ
  pos : ∀ i, 0 < e i
  one : e k = 1
  inj : Function.Injective e
  a : I → ℝ
  alg : ∀ i, IsAlgebraic ℚ (a i : ℂ)
  ha : ∀ i, 0 < a i
  bound : ∑ i, a i < 1
  b : ℝ
  slope : b ≤ a k
  hb : IsAlgebraic ℚ (b : ℂ)

def solution {I : Type} [Fintype I] (p : Row I) (x : ℝ) : Prop :=
  0 < x ∧ ∑ i, p.a i * Real.exp (x ^ p.e i) = 1 + p.b * x

def Positive : Prop := ∀ {I : Type} [Fintype I] (p : Row I), ∃! x, solution p x

def RealTest : Prop :=
  ∀ {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)]
    (p : ∀ i, Row (A i)) (j : ∀ i, A i) (x : ι → ℝ), (∀ i, solution (p i) (x i)) →
    (AlgebraicIndependent L (fun u : Σ i, A i =>
      if u.2 = j u.1 then (x u.1 : ℂ) else exp ((x u.1 : ℂ) ^ (p u.1).e u.2)) ↔
     Function.Injective (fun i => ((p i).b,Set.range fun k => ((p i).e k,(p i).a k))))

/-- The index n corresponds to m=n+2 terms. -/
def solves (r : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ ∑ j ∈ Finset.range (n+2), Real.exp (x^(j+1)) = ↑(n+3) + r*x

def Existence : Prop := ∀ (r : ℝ), r ≤ 1 → ∀ n, ∃! x, solves r n x

def Series : Prop :=
  ∀ {ι : Type} (n : ι → ℕ) (r x : ι → ℝ) (j : ∀ i, Fin (n i+2)),
    (∀ i, r i ≤ 1) → (∀ i, IsAlgebraic ℚ (r i : ℂ)) → (∀ i, solves (r i) (n i) (x i)) →
    (AlgebraicIndependent L (fun u : Σ i, Fin (n i+2) =>
      if u.2 = j u.1 then (x u.1 : ℂ) else exp ((x u.1 : ℂ) ^ (u.2.val+1))) ↔
     Function.Injective (fun i => (n i,r i)))

def terms (y : ℝ) (j : ℕ) := Real.exp (y^(j+1)) - 1
def slopes (y : ℝ) (j : ℕ) := Real.exp (y^(j+1)) * ((↑j+1) * y^j)

def limitEquation (r y : ℝ) : Prop :=
  0 < y ∧ y < 1 ∧ Summable (terms y) ∧ ∑' j, terms y j = 1 + r*y

open Filter Topology in
/-- This asymptotic and the two existence assertions require no
arithmetic input. The slope r need not be algebraic. -/
def Asymptotic : Prop :=
  ∀ (r : ℝ), r ≤ 1 → ∀ (x : ℕ → ℝ), (∀ n, solves r n (x n)) →
    StrictAnti x ∧ ∃ y : ℝ, limitEquation r y ∧ (∀ z, limitEquation r z → z = y) ∧
      Tendsto x atTop (𝓝 y) ∧ Summable (slopes y) ∧ r < ∑' j, slopes y j ∧
      Tendsto (fun n => (x n - y) / y^(n+3)) atTop
        (𝓝 (1 / ((1-y) * ((∑' j, slopes y j) - r))))

/-- The smallest nonconstant example at slope one. -/
def Seed : Prop :=
  ∃! x : ℝ, 0 < x ∧ Real.exp x + Real.exp (x^2) = 3+x ∧
    AlgebraicIndependent L (fun b : Bool => if b then (x : ℂ) else exp (x : ℂ))

end BlocksQuestions

