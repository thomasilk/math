module

public import MathLab.TwinData
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
The statements here need only Mathlib and the short data definitions
in MathLab/TwinData.lean. They use no OpenAI solution imports.
-/

@[expose] public section
noncomputable section
namespace Questions
open MathLab.Towers Complex
open scoped Classical

abbrev FieldInC := IntermediateField ℚ ℂ
abbrev Space := Submodule ℚ ℂ
abbrev Qbar := algebraicClosure ℚ ℂ
abbrev Diff := Derivation ℚ ℂ ℂ

def Discrepancy : Prop :=
  ∀ f : ℂ →+ ℂ, ∃ d : Diff, ∀ x : ℂ, d x - d (exp x) / exp x = f x

def Full (K : FieldInC) : Prop := ∀ a : ℂ, IsAlgebraic K a → a ∈ K

/-- K contains M and exp(M). Enforcing the exponential rule on M
forces every derivative on K to vanish. -/
def Rigid (M : Space) (K : FieldInC) : Prop :=
  M ≤ K.toSubmodule ∧ (∀ a ∈ M, exp a ∈ K) ∧
  ∀ d : Diff, (∀ a ∈ M, d a - d (exp a) / exp a = 0) → ∀ t ∈ K, d t = 0

/-- Algebraic closure inside the complex numbers. -/
def close (K : FieldInC) : FieldInC := (algebraicClosure K ℂ).restrictScalars ℚ

def field (M : Space) : FieldInC :=
  close (IntermediateField.adjoin ℚ ((M : Set ℂ) ∪ exp '' (M : Set ℂ)))

def Reconstruction : Prop := ∀ M K, Rigid M K → Full K → K = field M

def Common : Prop :=
  ∀ M N K L, Rigid M K → Rigid N L → Full K → Full L →
    K ⊓ L = field (M ⊓ N) ∧ Rigid (M ⊓ N) (K ⊓ L)

def Joint : Prop :=
  ∀ M N K L, Rigid M K → Rigid N L →
    close (K ⊔ L) = field (M ⊔ N) ∧ Rigid (M ⊔ N) (close (K ⊔ L))

def Modularity : Prop :=
  ∀ M N P K L B, Rigid M K → Rigid N L → Rigid P B → Full B → K ≤ B →
    close (K ⊔ (L ⊓ B)) = close (K ⊔ L) ⊓ B

def Compatible : Prop :=
  ∀ M N K L, Rigid M K → Rigid N L →
    ∀ d e : Diff, (∀ a ∈ K ⊓ L, d a = e a) →
      ∃ f : Diff, (∀ a ∈ K, f a = d a) ∧ ∀ a ∈ L, f a = e a

/-- State linear disjointness with explicit inclusions of the base. -/
def Apart (B K L : FieldInC) : Prop :=
  ∃ (h : B ≤ K) (k : B ≤ L),
    (IntermediateField.extendScalars h).LinearDisjoint (IntermediateField.extendScalars k)

def SharedBase : Prop :=
  ∀ M N K L, Rigid M K → Rigid N L → Full K → Full L → Apart (K ⊓ L) K L

def RelativeTest : Prop :=
  ∀ M N P K L B, Rigid M K → Rigid N L → Rigid P B → Full B →
    B ≤ K → B ≤ L → (Apart B K L ↔ M ⊓ N ≤ P)

/-- At each step adjoin all exponentials, then take relative algebraic closure. -/
def higher (K : FieldInC) : ℕ → FieldInC
  | 0 => K
  | n+1 => field (higher K n).toSubmodule

/-- Take all branches of logarithms. Every nonzero member of K
is the exponential of one of these inputs. -/
def lower (K : FieldInC) : ℕ → FieldInC
  | 0 => K
  | n+1 => field (Submodule.span ℚ (exp ⁻¹' (lower K n : Set ℂ)))

def upper (K : FieldInC) := iSup (higher K)
def lowerField (K : FieldInC) := iSup (lower K)

def Cheng : Prop := Apart Qbar (upper Qbar) (lowerField Qbar)

def RelativeTowers : Prop :=
  ∀ M K, Rigid M K → Full K → Apart K (upper K) (lowerField K) ∧
    upper K ⊓ lowerField K = K ∧
    ∀ z : ℂ, z ∈ upper K ∧ exp z ∈ lowerField K ↔ z ∈ M

def Both : Prop :=
  ∀ {I J : Type} (u : I → ℂ) (v : J → ℂ),
    (∀ i, u i ∈ upper Qbar) → (∀ j, exp (v j) ∈ lowerField Qbar) →
    (AlgebraicIndependent Qbar (Sum.elim (exp ∘ u) v) ↔
      LinearIndependent ℚ u ∧ LinearIndependent ℚ v)

def Separation : Prop :=
  ∀ M K, Rigid M K → Full K → ∀ {I : Type} (u : I → ℂ),
    (∀ i, u i ∈ upper K) → (∀ i j, u i - u j ∈ M → i = j) →
      LinearIndependent (lowerField K) (exp ∘ u)

def Exponentials : Prop :=
  ∀ {I : Type} (u : I → ℂ), (∀ i, u i ∈ upper Qbar) →
    (AlgebraicIndependent (lowerField Qbar) (exp ∘ u) ↔ LinearIndependent ℚ u)


/-- A schedule may be finite or countably infinite, with unused positions. -/
def directions (M : Space) (p : ℕ → Call) (S : Set ℕ) : Space :=
  M ⊔ Submodule.span ℚ ((fun i => (p i).z) '' S)

def record (M : Space) (p : ℕ → Call) (S : Set ℕ) := field (directions M p S)

def valid (M : Space) (p : ℕ → Call) (S : Set ℕ) : Prop :=
  ∀ i ∈ S, (p i).given ∈ record M p (S ∩ Set.Iio i)

def retain (M : Space) (p : ℕ → Call) (S : Set ℕ) : Set ℕ :=
  {i ∈ S | (p i).z ∉ directions M p (S ∩ Set.Iio i)}

def out (p : ℕ → Call) (S : Set ℕ) (i : S) := (p i).answer
def x (p : ℕ → Call) (S : Set ℕ) (i : S) := (p i).z

def Recipe : Prop :=
  ∀ M K, Rigid M K → Full K → ∀ p S, valid M p S →
    (AlgebraicIndependent K (out p S) ↔ LinearIndependent ℚ (M.mkQ ∘ x p S))

def Absolute : Prop :=
  ∀ p S, valid ⊥ p S →
    (AlgebraicIndependent Qbar (out p S) ↔ LinearIndependent ℚ (x p S))

def Optimal : Prop :=
  ∀ M K, Rigid M K → Full K → ∀ p S, valid M p S →
    AlgebraicIndependent K (out p (retain M p S)) ∧
    record M p (retain M p S) = record M p S ∧
    ∀ L, Full L → K ≤ L → (∀ i ∈ retain M p S, (p i).answer ∈ L) → record M p S ≤ L

def Compare : Prop :=
  ∀ M K, Rigid M K → Full K → ∀ p q S T, valid M p S → valid M q T →
    (record M p S ⊓ record M q T = field (directions M p S ⊓ directions M q T)) ∧
    (record M p S ≤ record M q T ↔ directions M p S ≤ directions M q T) ∧
    (Apart K (record M p S) (record M q T) ↔ directions M p S ⊓ directions M q T = M) ∧
    Apart (record M p S ⊓ record M q T) (record M p S) (record M q T)

open Branch

def Histories : Prop := Function.Injective Branch.value ∧ ∀ p : Branch, p.value ≠ 0

def Forest : Prop :=
  ∀ K : FieldInC, Qbar ≤ K → K ≤ lowerField Qbar →
    ∀ {I : Type} (p : I → Branch) (a : I → Qbarˣ) (b : I → Qbar),
    AlgebraicIndependent K (fun i => value (.step (p i) (a i) (b i))) ↔
    LinearIndependent ℚ (weight ∘ p)

def Delay : Prop :=
  ∀ {I : Type} (p : I → Branch) (a c : I → Qbarˣ) (b d : I → Qbar),
    AlgebraicIndependent (higher Qbar 1) (fun i =>
      value (.step (.step (p i) (a i) (b i)) (c i) (d i))) ↔
    LinearIndependent ℚ (fun i => restricted (p i) (a i))

def Prefixes : Prop :=
  ∀ {I : Type} (p : I → Branch) (b d : I → Qbar),
    AlgebraicIndependent (higher Qbar 1)
      (fun i => value (.step (.step (p i) 1 (b i)) 1 (d i))) ↔ Function.Injective p

/-- Group equal monomial weights in a polynomial in the normalized
last outputs. The entire relation is equivalent to vanishing of each
group's coefficient sum. -/
def Relations : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → Branch) (m : J → I → ℕ)
    (c : J → lowerField Qbar),
    ∑ j, (c j : ℂ) * ∏ i, exp (p i).value ^ m j i = 0 ↔
      (∑ j, Finsupp.single (∑ i, m j i • (p i).weight) (c j) : Weight →₀ lowerField Qbar) = 0

end Questions

