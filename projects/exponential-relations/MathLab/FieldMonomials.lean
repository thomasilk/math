module

public import MathLab.FieldMany
public import Mathlib.Data.Finsupp.Weight

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open MvPolynomial Finsupp
variable {ι J : Type} {z : ι → ℂ}
local notation "F" => Liouvillian
local notation "Poly" => MvPolynomial ι F

/-- All nonlinear coefficients of a form vanish. -/
theorem forms_zero {p : Poly} (hp : p ∈ forms ι) (d : ι →₀ ℕ) (hd : 2 ≤ d.degree) :
    p.coeff d = 0 := by
  classical
  induction hp using Submodule.span_induction with
  | mem p h =>
    rcases h with ⟨i,rfl⟩|⟨c,rfl⟩
    · rw [coeff_X,ite_eq_right]
      intro he
      rw [← he,degree_single] at hd
      omega
    · apply coeff_C_of_ne_zero
      intro he
      simp [he] at hd
  | zero => simp
  | add p q _ _ hp hq => simp [hp,hq]
  | smul a p _ hp => rw [coeff_smul,hp,smul_zero]

/-- Every distinct monomial of total degree at least two supplies a new
independent exponential. This works for arbitrarily many variables. -/
theorem monomials (hd : Discrepancy) (hz : ∀ i, z i ∈ W)
    (hi : AlgebraicIndependent F z) (m : J → ι →₀ ℕ) (hm : Function.Injective m)
    (hu : ∀ j, 2 ≤ (m j).degree) :
    AlgebraicIndependent A (fun j => exp (aeval z (monomial (m j) (1 : F)))) := by
  classical
  apply (many_independent_iff hd hz hi (fun j => monomial (m j) 1)).mpr
  intro T a ha j hj
  have hc := forms_zero ha _ (hu j)
  rw [coeff_sum,Finset.sum_eq_single_of_mem j hj] at hc
  · rw [coeff_smul,coeff_monomial,ite_eq_left rfl] at hc
    simpa using hc
  · intro l _ hl
    rw [coeff_smul,coeff_monomial,ite_eq_right (hm.ne hl),smul_zero]

/-- The union of the original logarithms and the new exponentials is
independent over the elementary field. -/
theorem together (hz : ∀ i, z i ∈ W) (hi : AlgebraicIndependent F z) {y : J → ℂ}
    (hy : AlgebraicIndependent A y) :
    AlgebraicIndependent F (Sum.elim y z) := by
  let _ : Algebra F A := (IntermediateField.inclusion elementary_A).toAlgebra
  have : IsScalarTower F A ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply hi.sumElim_of_tower _ hy
  rintro a ⟨i,rfl⟩
  exact ⟨⟨_,W_mem_A (hz i)⟩,rfl⟩

/-- A formula for the value of the monomial, expressed without polynomials. -/
theorem eval_one (d : ι →₀ ℕ) : aeval z (monomial d (1 : F)) = d.prod (fun i n => z i ^ n) := by
  rw [aeval_monomial,map_one,one_mul]

end MathLab.ClosedTuples

