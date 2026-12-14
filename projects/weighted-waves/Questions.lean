module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
Statement file. The definitions and the questions import Mathlib only.
The ambient unit ball is open and volume is the Euclidean volume measure.
The frequency convention here is exp(i ⟪u,t⟫).
-/

@[expose] public section
noncomputable section
namespace Questions
open MeasureTheory Metric Filter Complex

def Discrepancy : Prop :=
  ∀ f : ℂ →+ ℂ, ∃ d : Derivation ℚ ℂ ℂ, ∀ z : ℂ, d z - d (exp z) / exp z = f z

/-- Adjoin all algebraic numbers, exponentials and every logarithm, repeatedly. -/
def constants : IntermediateField ℚ ℂ :=
  sInf {K | (∀ z : ℂ, IsAlgebraic K z → z ∈ K) ∧ (∀ z : ℂ, z ∈ K ↔ exp z ∈ K)}

def P : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, x => 2+x
  | n+2, x => (4*(n:ℂ)+6)*P (n+1) x + x^2*P n x

def line (n : ℕ) (r : ℝ) : ℂ :=
  ∫ s in (-1:ℝ)..1, (↑((1-s^2)^n : ℝ):ℂ) * exp (I*↑(r*s))

def roots : Set ℝ := {r | 0 < r ∧ ∃ n : ℕ, 0 < n ∧ line n r = 0}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def wave (u t : E) := exp (I*↑(inner ℝ u t))

/-- The power is part of the test. Different pairs may use different powers. -/
def test (k : ℕ) (u v : E) : ℂ :=
  ∫ t in ball (0:E) 1, (↑((1-‖t‖^2)^k : ℝ) : ℂ) * (wave u t * star (wave v t))

/-- A more permissive test, with q = 1 - ‖t‖². -/
def mixture (l : ℕ) (a b c : ℝ) (u v : E) : ℂ :=
  ∫ t in ball (0:E) 1, (↑(a+b*(1-‖t‖^2)+c*(1-‖t‖^2)^l : ℝ) : ℂ) *
    (wave u t * star (wave v t))

def feasible {ι : Type} (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ι → ι → ℕ) : Prop :=
  ∃ z : ι → E, ∀ i j, i ≠ j → test (k i j) (z i) (z j) = 0

end

/-! Part I. These statements require no discrepancy input. -/

def Slice : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → ∀ (k : ℕ) (u v : E),
      test k u v = 0 ↔ line (m+k) ‖u-v‖ = 0

def Equation : Prop :=
  ∀ (n : ℕ) (r : ℝ), 0 < r → (line n r = 0 ↔
    exp (2*I*r) * P n (-(2*I*r)) = P n (2*I*r))

def Spacing : Prop :=
  ∀ (n : ℕ) (R : ℝ), 0 ≤ R →
    ∃ r : ℝ, R < r ∧ r ≤ R+(n+2 : ℝ)*Real.pi ∧ line n r = 0

/-- Every prescribed target distance increases by less than ε after rescaling.
The target family may have coincidences or lie in a lower-dimensional space. -/
def Approximation : Prop :=
  ∀ {ι E F : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → Fintype.card ι ≤ 2*m+2 →
    ∀ (w : ι → F) (k : ι → ι → ℕ), (∀ i j, k i j = k j i) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∃ z : ι → E, ∀ i j, i ≠ j →
      test (k i j) (z i) (z j) = 0 ∧ ‖w i-w j‖ < ‖z i-z j‖/R ∧
        ‖z i-z j‖/R < ‖w i-w j‖+ε

def EveryPattern : Prop :=
  ∀ {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → Nonempty (ι ↪ Fin (2*m+2)) →
    ∀ k : ι → ι → ℕ, (∀ i j, k i j = k j i) → feasible E k

/-- For d = 2m+1, the threshold is √((d+2)(d+4)). -/
def ThreePowers : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → ∀ u v : E,
      Real.sqrt ((2*m+3 : ℝ)*(2*m+5)) < ‖u-v‖ →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ mixture 3 a b c u v = 0

def InfiniteFamily : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 →
    ∃ z : ℕ → E, Function.Injective z ∧ ∀ i j, i ≠ j →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ mixture 3 a b c (z i) (z j) = 0

def TwoPowers : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    Module.finrank ℝ E = 3 →
    ∃ z : ℕ → E, Function.Injective z ∧
      (∃ e : E, ‖e‖ = 1 ∧ ∀ j, z j = (j:ℝ) • ((2*Real.pi) • e)) ∧
      ∀ i j, i ≠ j → ∃ c : ℝ, 0 < c ∧ mixture 2 1 0 c (z i) (z j) = 0


/-! Part II. Each proof here has a single extra input, Discrepancy.
The accompanying export supplies OpenAI's published proof of that input. -/

def TwistedRoots : Prop :=
  ∀ (ι : Type) (z : ι → ℂ) (n : ι → ℕ), (∀ i, 0 < n i) →
    (∀ i, z i ≠ 0 ∧ ∃ α : ℂ, IsAlgebraic ℚ α ∧ α ≠ 0 ∧
      exp (z i) * P (n i) (-(z i)) = α * P (n i) (z i)) →
    (∀ i j, z i = z j ∨ z i = -z j → i = j) → AlgebraicIndependent constants z

def PositiveRoots : Prop :=
  AlgebraicIndependent constants (fun r : roots => (r.val : ℂ))

def UniquePower : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → 0 < m →
    ∀ (k l : ℕ) (u v p q : E), test k u v = 0 → test l p q = 0 →
      ‖u-v‖ = ‖p-q‖ → k = l

def Upper : Prop :=
  ∀ {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → 0 < m →
    ∀ w : ι → E, (∀ i j, i ≠ j → ∃ k, test k (w i) (w j) = 0) →
      Nonempty (ι ↪ Fin (2*m+2))

def Affine : Prop :=
  ∀ {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → 0 < m →
    ∀ w : ι → E, (∀ i j, i ≠ j → ∃ k, test k (w i) (w j) = 0) →
      AffineIndependent ℝ w

/-- All assignments are allowed, even directed ones. The necessary symmetry
says the two directions of each edge must use the same power. -/
def ExactCriterion : Prop :=
  ∀ {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → 0 < m →
    ∀ k : ι → ι → ℕ, feasible E k ↔
      Nonempty (ι ↪ Fin (2*m+2)) ∧ ∀ i j, k i j = k j i

/-- One measure for the whole family. Power zero is ordinary volume. -/
def Maximum : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → 0 < m → ∀ k : ℕ,
    IsGreatest {N : ℕ | ∃ w : Fin N → E, ∀ i j, i ≠ j → test k (w i) (w j) = 0} (2*m+2)

end Questions

