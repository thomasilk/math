module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace Questions
open Finset Function
open scoped Classical

/-! A formulation of the finite code problem using sets and functions.
The entropy, analytical duality and probability proofs live elsewhere. -/

def Latin {A : Type} (op : A → A → A) : Prop :=
  (∀ a, Injective (op a)) ∧ ∀ b, Injective fun a => op a b

variable {I A : Type} [Fintype I] [Fintype A] {R : I → Type} [∀ i, Fintype (R i)]

def Fits (f : ∀ i, A → R i) (b : I → ℝ) {n : ℕ} (s : Finset (Fin n → A)) : Prop :=
  s.Nonempty ∧ ∀ i, Real.log (s.image (fun w j => f i (w j))).card ≤ n * b i

def MeasurementBound : Prop :=
  ∀ (I A : Type) [Fintype I] [Fintype A] (R : I → Type) [∀ i, Fintype (R i)]
    (op : A → A → A) (v : ∀ i, R i → R i → R i) (f : ∀ i, A → R i),
    Latin op → (∀ i, Latin (v i)) → (∀ i x y, f i (op x y) = v i (f i x) (f i y)) →
    ∀ (x : A) (b : I → ℝ), (∀ i, 0 ≤ b i) →
      ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        (∀ s : Finset (Fin n → A), Fits f b s → Real.log s.card ≤ n*C) ∧
        ∃ t : Fin n → Finset A, (∀ j, x ∈ t j) ∧
          (∀ j k, j ≤ k → t k ⊆ t j) ∧ Fits f b (Fintype.piFinset t) ∧
          n*C ≤ Real.log (Fintype.piFinset t).card + Real.log (Fintype.card A) ∧
          (1 < Fintype.card A →
            n*C < Real.log (Fintype.piFinset t).card + Real.log (Fintype.card A))

/-- For binary coordinates, one symbol is the best universal loss bound.
At the indicated length only singletons fit. At all larger lengths codes
reach the stated slope within the same fixed additive allowance. -/
def Sharp : Prop :=
  ∀ (m n : ℕ), 0 < n → ∀ w : ℝ, 0 ≤ w → w < 1 →
    let f := fun i : Fin m => fun x : Fin m → Bool => x i
    let L := Real.log (Fintype.card (Fin m → Bool))
    ∃ b C : ℝ, 0 ≤ b ∧ w*L ≤ n*C ∧
      (∀ s : Finset (Fin n → Fin m → Bool), Fits f (fun _ => b) s → s.card = 1) ∧
      (∀ k : ℕ, ∃ s : Finset (Fin k → Fin m → Bool),
        Fits f (fun _ => b) s ∧ k*C ≤ Real.log s.card + L)

end Questions

