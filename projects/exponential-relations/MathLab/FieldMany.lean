module

public import MathLab.FieldAffine
public import MathLab.FieldShadow

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open MvPolynomial
variable {ι J : Type} {z : ι → ℂ}
local notation "F" => Liouvillian
local notation "Poly" => MvPolynomial ι F

/-- A rational affine form stays in W when evaluated on W. -/
theorem eval_form (hz : ∀ i, z i ∈ W) {p : Poly} (hp : p ∈ forms ι) :
    aeval z p ∈ W := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    rcases h with ⟨i,rfl⟩|⟨c,rfl⟩
    · rw [aeval_X]
      exact hz i
    · rw [aeval_C]
      exact elementary_W c.property
  | zero => rw [map_zero]; exact W.zero_mem
  | add p q _ _ hp hq => rw [map_add]; exact W.add_mem hp hq
  | smul a p _ hp => rw [map_rat_smul]; exact W.smul_mem a hp

/-- The converse holds for independent logarithms. Membership of the
exponential in A can be read directly from the polynomial. -/
theorem many_iff (hd : Discrepancy) (hz : ∀ i, z i ∈ W)
    (hi : AlgebraicIndependent F z) (p : Poly) :
    exp (aeval z p) ∈ A ↔ p ∈ forms ι := by
  refine ⟨fun h => ?_,eval_form hz⟩
  have he : aeval z p ∈ Algebra.adjoin F (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  have ha : IsAlgebraic (Algebra.adjoin F (Set.range z)) (aeval z p) :=
    isAlgebraic_algebraMap (A := ℂ) (⟨_,he⟩ : Algebra.adjoin F (Set.range z))
  obtain ⟨q,hq,hh⟩ := form_from_span z (shadow hd hz hi h ha)
  have heq : q = p := hi hh
  rwa [← heq]

theorem eval_A (hz : ∀ i, z i ∈ W) (p : Poly) : aeval z p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact elementary_A a.property
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul,aeval_X]; exact A.mul_mem hp (W_mem_A (hz i))

/-- If the polynomials are independent modulo rational affine forms, their
exponentials are independent over A, and the condition is necessary. -/
theorem many_independent_iff (hd : Discrepancy) (hz : ∀ i, z i ∈ W)
    (hi : AlgebraicIndependent F z) (p : J → Poly) :
    AlgebraicIndependent A (fun j => exp (aeval z (p j))) ↔
      ∀ (T : Finset J) (m : J → ℤ), (∑ j ∈ T, m j • p j) ∈ forms ι → ∀ j ∈ T, m j = 0 := by
  refine (exp_iff hd (z := fun j => aeval z (p j)) (fun j => eval_A hz (p j))).trans ?_
  rw [independentMod_iff]
  simp_rw [← many_iff hd hz hi, map_sum, map_zsmul]
  rfl

end MathLab.ClosedTuples

