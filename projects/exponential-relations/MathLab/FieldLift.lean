module

public import MathLab.FieldStack

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open MvPolynomial Finsupp
variable {K L : IntermediateField ℚ ℂ} {ι J : Type} {z : ι → ℂ}

/-- For independent variables, the distinct nonconstant monomials are
rationally independent even after quotienting by the coefficient field. -/
theorem lift_monomials (hi : AlgebraicIndependent K z)
    (m : J → ι →₀ ℕ) (hm : Function.Injective m) (hu : ∀ j, m j ≠ 0) :
    IndependentMod K.toSubmodule (fun j => (m j).prod (fun i n => z i ^ n)) := by
  classical
  rw [independentMod_iff]
  intro T a ha j hj
  let c : K := ⟨_,ha⟩
  let p := ∑ i ∈ T, a i • monomial (m i) (1 : K)
  have he : aeval z p = aeval z (C c) := by
    unfold p
    simp only [map_sum,map_zsmul,aeval_monomial,map_one,one_mul,aeval_C]
    rfl
  have hc : p.coeff (m j) = 0 := by rw [hi he,coeff_C_of_ne_zero (hu j)]
  unfold p at hc
  rw [coeff_sum,Finset.sum_eq_single_of_mem j hj] at hc
  · rw [coeff_smul,coeff_monomial,ite_eq_left rfl] at hc
    simpa using hc
  · intro l _ hl
    rw [coeff_smul,coeff_monomial,ite_eq_right (hm.ne hl),smul_zero]

theorem lift_mem (h : ∀ i, z i ∈ L) (m : ι →₀ ℕ) :
    m.prod (fun i n => z i ^ n) ∈ L :=
  L.prod_mem (fun i _ => L.pow_mem (h i) (m i))

/-- If z gives the new layer over K, taking exponentials of all nonconstant
monomials in z gives an independent family over the next field L. -/
theorem lift_independent (hd : Discrepancy) (r : Rigid K.toSubmodule L)
    (hz : ∀ i, z i ∈ L) (hi : AlgebraicIndependent K z)
    (m : J → ι →₀ ℕ) (hm : Function.Injective m) (hu : ∀ j, m j ≠ 0) :
    AlgebraicIndependent L (fun j => exp ((m j).prod (fun i n => z i ^ n))) :=
  r.exponentials hd (fun j => lift_mem hz (m j)) (lift_monomials hi m hm hu)

end MathLab.ClosedTuples

