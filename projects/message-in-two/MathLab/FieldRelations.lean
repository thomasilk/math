module

public import MathLab.FieldForward
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open MvPolynomial
variable {ι : Type} {z : ι → ℂ} {M : Submodule ℚ ℂ} {B : IntermediateField ℚ ℂ}

/-- Clear rational denominators once, before exponentiating. -/
theorem independentMod_iff :
    IndependentMod M z ↔ ∀ (T : Finset ι) (m : ι → ℤ),
      (∑ i ∈ T, m i • z i) ∈ M → ∀ i ∈ T, m i = 0 := by
  unfold IndependentMod
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  have aux (T : Finset ι) (m : ι → ℤ) :
      ∑ i ∈ T, m i • (M.mkQ ∘ z) i = 0 ↔ (∑ i ∈ T, m i • z i) ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simp only [map_zsmul, Function.comp_apply]
  simp_rw [aux]

/-- Every equation among the evaluated variables must also hold after replacing
them by arbitrary complex numbers, if they are algebraically independent. -/
theorem substitute (h : AlgebraicIndependent B z) {p q : MvPolynomial ι B}
    (e : aeval z p = aeval z q) (w : ι → ℂ) : aeval w p = aeval w q :=
  congrArg (aeval w) (h e)

/-- Algebraically independent points cannot have an affine rational relation
with a constant in the base field. -/
theorem affine (h : AlgebraicIndependent B z) : IndependentMod B.toSubmodule z := by
  classical
  rw [independentMod_iff]
  intro T m hm j hj
  let c : B := ⟨_,hm⟩
  let p : MvPolynomial ι B := ∑ i ∈ T, m i • X i
  have he : aeval z p = aeval z (C c) := by
    simp only [p, map_sum, map_zsmul, aeval_X, aeval_C]
    rfl
  have eq (w : ι → ℂ) : ∑ i ∈ T, m i • w i = (c : ℂ) := by
    have hu := substitute h he w
    simp only [p, map_sum, map_zsmul, aeval_X, aeval_C] at hu
    exact hu
  have zero : (c : ℂ) = 0 := by simpa using (eq (fun _ => 0)).symm
  have hv := eq (fun i => if i = j then 1 else 0)
  rw [zero, Finset.sum_eq_single_of_mem j hj] at hv
  · simpa using hv
  · intro i _ hn
    simp [hn]

/-- Products with nonnegative exponents test the same information as all
integer exponents, with negative powers moved to the other side. -/
def Products (B : IntermediateField ℚ ℂ) (u : ι → ℂ) : Prop :=
  ∀ (T : Finset ι) (r s : ι → ℕ) (c : B),
    (∏ i ∈ T, u i ^ r i) = (c : ℂ) * ∏ i ∈ T, u i ^ s i →
      ∀ i ∈ T, r i = s i

theorem products_of_independent (h : AlgebraicIndependent B z) : Products B z := by
  classical
  intro T r s c he j hj
  let p : MvPolynomial ι B := ∏ i ∈ T, (X i) ^ r i
  let q : MvPolynomial ι B := C c * ∏ i ∈ T, (X i) ^ s i
  have hu : aeval z p = aeval z q := by
    simp only [p, q, map_prod, map_pow, aeval_X, aeval_C, map_mul]
    exact he
  have eq (w : ι → ℂ) : (∏ i ∈ T, w i ^ r i) = (c : ℂ) * ∏ i ∈ T, w i ^ s i := by
    have hv := substitute h hu w
    simp only [p, q, map_prod, map_pow, aeval_X, aeval_C, map_mul] at hv
    exact hv
  have hc : (c : ℂ) = 1 := by simpa using (eq (fun _ => 1)).symm
  let w (i : ι) : ℂ := if i = j then 2 else 1
  have test (u : ι → ℕ) : ∏ i ∈ T, w i ^ u i = (2 : ℂ) ^ u j := by
    rw [Finset.prod_eq_single_of_mem j hj]
    · simp [w]
    · intro i _ hn
      simp [w, hn]
  have hv := eq w
  rw [hc,one_mul,test,test] at hv
  have hn : (2 : ℕ) ^ r j = (2 : ℕ) ^ s j := by exact_mod_cast hv
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hn

end MathLab.ClosedTuples

