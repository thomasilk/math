import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Order.LiminfLimsup

/-!
Statements only. This file imports Mathlib, with no reference to the proof.
All operators are bounded and complex-linear. The theorems use complete spaces
when needed. We write m for the delay (at least one) and r for a block length.
-/
noncomputable section
namespace Questions
open Filter
open scoped Classical
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def tau (T : X →L[ℂ] X) (m : ℕ) : ENNReal :=
  liminf (fun n : ℕ => ENNReal.ofReal ((n:ℝ) * ‖T^(m*n)‖ ^ (1 / (n:ℝ)))) atTop

def phi (T : X →L[ℂ] X) (x : X) (ξ : X →L[ℂ] ℂ) (z : ℂ) : ℂ :=
  z * ξ (Ring.inverse (1 - z • T) x)

def K (T F : X →L[ℂ] X) : Set ℂ :=
  {a : ℂ | spectralRadius ℂ (T + a • F) = 0}

def rankOne (F : X →L[ℂ] X) : Prop :=
  Module.rank ℂ (LinearMap.range F.toLinearMap) = 1

def delayed (T F : X →L[ℂ] X) (m : ℕ) : Prop :=
  ∀ j < m-1, F*T^j*F = 0

def part (M : Submodule ℂ X) : Prop :=
  M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set X)

def keeps (T : X →L[ℂ] X) (M : Submodule ℂ X) : Prop :=
  ∀ y ∈ M, T y ∈ M

def hasPart (T : X →L[ℂ] X) : Prop :=
  ∃ M : Submodule ℂ X, part M ∧ keeps T M

def shared (T F : X →L[ℂ] X) : Prop :=
  ∃ M : Submodule ℂ X, part M ∧ keeps T M ∧ keeps (T+F) M

def between (F : X →L[ℂ] X) (M : Submodule ℂ X) : Prop :=
  (∀ y, F y ∈ M) ∧ (∀ y ∈ M, F y = 0)

/-- Starting at y, apply step i with scalar a(i), starting at i = 0. -/
def run (T F : X →L[ℂ] X) (a : ℕ → ℂ) (y : X) : ℕ → X
  | 0 => y
  | n+1 => T (run T F a y n) + a n • F (run T F a y n)

def allBlocks (T F : X →L[ℂ] X) (r : ℕ) (M : Submodule ℂ X) : Prop :=
  ∀ (a : ℕ → ℂ) (y : X), y ∈ M → run T F a y r ∈ M

/-- All words of length r in T and T+F end in M when started at y. -/
def binaryWords (T F : X →L[ℂ] X) (M : Submodule ℂ X) : ℕ → X → Prop
  | 0, y => y ∈ M
  | n+1, y => binaryWords T F M n (T y) ∧ binaryWords T F M n ((T+F) y)

def sharesBlock (T F : X →L[ℂ] X) (r : ℕ) : Prop :=
  ∃ M : Submodule ℂ X, part M ∧ allBlocks T F r M

/-! Spectral rigidity and a restricted answer to Tcaciuc's Question 2. -/

def Rigidity (T : X →L[ℂ] X) (m : ℕ) : Prop :=
  0 < m → tau T m ≠ ⊤ → spectralRadius ℂ T = 0 ∧
  ∀ (x : X) (ξ : X →L[ℂ] ℂ), (∀ j < m-1, ξ ((T^j) x) = 0) →
    let b := ξ ((T^(m-1)) x)
    (spectralRadius ℂ (T + ξ.smulRight x) = 0 ↔
      ∀ z, phi T x ξ z = 1 - Complex.exp (-b*z^m)) ∧
    (spectralRadius ℂ (T + ξ.smulRight x) = 0 →
      Real.exp 1 * ‖b‖ ≤ (tau T m).toReal ∧
      K T (ξ.smulRight x) = (if b = 0 then Set.univ else {0,1}) ∧
      (b ≠ 0 → ∀ i : ℕ, ξ ((T^i) x) ≠ 0 ↔ m ∣ i+1))

def OneStep (T F : X →L[ℂ] X) (m : ℕ) : Prop :=
  0 < m → tau T m = 0 → rankOne F → delayed T F m →
    spectralRadius ℂ (T+F) = 0 →
    ∃ M : Submodule ℂ X, part M ∧ between F M ∧ ∀ a : ℂ, keeps (T+a • F) M

def OneTest (T : X →L[ℂ] X) (m : ℕ) : Prop :=
  0 < m → tau T m = 0 →
    (hasPart T ↔ ∃ F : X →L[ℂ] X, rankOne F ∧ delayed T F m ∧ spectralRadius ℂ (T+F) = 0)

def SquareTest (T : X →L[ℂ] X) : Prop :=
  tau T 2 = 0 →
    (hasPart T ↔ ∃ F : X →L[ℂ] X, rankOne F ∧ F^2 = 0 ∧ spectralRadius ℂ (T+F) = 0)

def SquareConclusion (T F : X →L[ℂ] X) : Prop :=
  tau T 2 = 0 → rankOne F → F^2 = 0 → spectralRadius ℂ (T+F) = 0 →
    ∃ M : Submodule ℂ X, part M ∧ between F M ∧ ∀ a : ℂ, keeps (T+a • F) M

/-! Arbitrary products, including a criterion without any spectral hypothesis. -/

def FullBlock (T F : X →L[ℂ] X) (m : ℕ) : Prop :=
  1 < m → tau T m ≠ ⊤ → rankOne F → delayed T F m → spectralRadius ℂ (T+F) = 0 →
    ∃ M : Submodule ℂ X, part M ∧ between F M ∧ keeps (T^m) M ∧ allBlocks T F m M

def WhichLengths (T F : X →L[ℂ] X) (m : ℕ) : Prop :=
  0 < m → tau T m ≠ ⊤ → rankOne F → delayed T F m → spectralRadius ℂ (T+F) = 0 →
    ∀ r : ℕ, 0 < r → (sharesBlock T F r ↔ shared T F ∨ 1 < r.gcd m)

def MomentRule (T : X →L[ℂ] X) (x : X) (ξ : X →L[ℂ] ℂ) (m r : ℕ) : Prop :=
  0 < m → 0 < r → (∀ i : ℕ, ξ ((T^i) x) ≠ 0 ↔ m ∣ i+1) →
    ∀ M : Submodule ℂ X, allBlocks T (ξ.smulRight x) r M ↔
      keeps (T^r) M ∧ (∀ y ∈ M, ∀ k j : ℕ, ξ ((T^k) y) ≠ 0 →
        r.gcd m ∣ k+j+1 → (T^j) x ∈ M)

/-! Explicit examples on c₀ with the supremum norm. -/

abbrev C0 := ZeroAtInftyContinuousMap ℕ ℂ

def height (m p i : ℕ) : ℝ := ((i/m).factorial : ℝ)^p

def shiftFormula (T : C0 →L[ℂ] C0) (m p : ℕ) : Prop :=
  ∀ y : C0, ∀ i : ℕ, T y i = ↑(height m p i / height m p (i+1)) * y (i+1)

def ShiftRates (m p : ℕ) : Prop :=
  0 < m → 0 < p → ∃ T : C0 →L[ℂ] C0, shiftFormula T m p ∧
    (∀ n : ℕ, ‖T^n‖ = (height m p n)⁻¹) ∧
    (∀ k : ℕ, 0 < k →
      (k*p < m → tau T k = ⊤) ∧
      (k*p = m → tau T k = ENNReal.ofReal (p * Real.exp 1)) ∧
      (m < k*p → tau T k = 0))

def Separation : Prop :=
  ∃ T F : C0 →L[ℂ] C0, shiftFormula T 3 2 ∧
    (∀ y : C0, ∀ i : ℕ, F y i = if i = 0 then y 1 else 0) ∧
    tau T 1 = ⊤ ∧ tau T 2 = 0 ∧ spectralRadius ℂ T = 0 ∧
    rankOne F ∧ F^2 = 0 ∧ spectralRadius ℂ (T+F) = 0

def model (T F : C0 →L[ℂ] C0) (m : ℕ) : Prop :=
  shiftFormula T m 1 ∧
  ∀ y : C0, ∀ i : ℕ, F y i =
    y 0 * (if i % m = m-1 then (-1:ℂ)^(i/m) / ((i/m:ℕ)+1:ℂ) else 0)

def Sharp (m : ℕ) : Prop :=
  0 < m → ∃ T F : C0 →L[ℂ] C0, model T F m ∧
    rankOne F ∧ delayed T F m ∧ F*T^(m-1)*F = F ∧
    tau T m = ENNReal.ofReal (Real.exp 1) ∧
    spectralRadius ℂ T = 0 ∧ spectralRadius ℂ (T+F) = 0 ∧ K T F = {0,1} ∧
    hasPart T ∧ ¬shared T F ∧
    (∀ r : ℕ, 0 < r → (sharesBlock T F r ↔ 1 < r.gcd m))

def AllSpaces (m : ℕ) : Prop :=
  0 < m → ∃ T F : C0 →L[ℂ] C0, model T F m ∧
    ∀ r : ℕ, 0 < r →
    (∀ M : Submodule ℂ C0, IsClosed (M : Set C0) ∧ allBlocks T F r M ↔
      ∃ S : Set ℕ, S ⊆ Set.Iio (r.gcd m) ∧
        ∀ y : C0, y ∈ M ↔ ∀ i : ℕ, y i ≠ 0 → i % (r.gcd m) ∈ S) ∧
    Nat.card {M : Submodule ℂ C0 // IsClosed (M : Set C0) ∧ allBlocks T F r M} = 2^(r.gcd m)

end Questions
