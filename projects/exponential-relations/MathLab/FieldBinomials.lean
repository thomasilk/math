module

public import MathLab.FieldCharacters

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open MvPolynomial
open scoped QuotientGroup

variable {ι J : Type} {z : ι → ℂ}
local notation "Poly" => MvPolynomial ι A

/-- All two-term identities between monomials evaluated at the exponentials.
The coefficient is in the large field. -/
def binomials (z : ι → ℂ) : Set Poly :=
  {p | ∃ (m n : ι →₀ ℕ) (u : A), p = monomial m 1 - monomial n u ∧
    aeval (exp ∘ z) p = 0}

/-- The exponent accompanying a monomial. -/
def argument (z : ι → ℂ) (m : ι →₀ ℕ) : ℂ := m.sum (fun i k => k • z i)

theorem argument_mem (hz : ∀ i, z i ∈ A) (m : ι →₀ ℕ) : argument z m ∈ A := by
  unfold argument Finsupp.sum
  exact A.sum_mem (fun i _ => A.toSubmodule.nsmul_mem (hz i) (m i))

theorem argument_eval (m : ι →₀ ℕ) (c : A) :
    aeval (exp ∘ z) (monomial m c) = (c : ℂ) * exp (argument z m) := by
  rw [aeval_monomial]
  unfold argument Finsupp.sum Finsupp.prod
  rw [exp_sum]
  simp only [nsmul_eq_mul,exp_nat_mul,Function.comp_apply]
  rfl

/-- A linear map defined first on independent elements, then extended. -/
theorem prescribe {E : Type} [AddCommGroup E] [Module A E] {u : J → ℂ}
    (h : LinearIndependent A u) (v : J → E) : ∃ f : ℂ →ₗ[A] E, ∀ i, f (u i) = v i := by
  let g := (Finsupp.linearCombination A v).comp h.repr
  obtain ⟨f,hf⟩ := g.exists_extend
  refine ⟨f, fun i => ?_⟩
  let a : Submodule.span A (Set.range u) :=
    ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine (LinearMap.congr_fun hf a).trans ?_
  unfold g
  rw [LinearMap.comp_apply, h.repr_eq_single i a rfl, Finsupp.linearCombination_single, one_smul]

/-- Every equation among the exponentials is a linear combination of binomials.
No products by auxiliary polynomials are needed. -/
theorem binomial_span (hd : Discrepancy) (hz : ∀ i, z i ∈ A) :
    LinearMap.ker (aeval (R := A) (exp ∘ z)).toLinearMap =
      Submodule.span A (binomials z) := by
  let I := Submodule.span A (binomials z)
  have heasy : I ≤ LinearMap.ker (aeval (R := A) (exp ∘ z)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro p ⟨_,_,_,_,h⟩
    exact h
  let key : (ι →₀ ℕ) → ℂ ⧸ W := W.mkQ ∘ argument z
  let r (i : Set.range key) := i.property.choose
  have hr (i : Set.range key) : key (r i) = i.val := i.property.choose_spec
  let u := argument z ∘ r
  have hi : LinearIndependent A (exp ∘ u) := by
    apply distinct_characters hd (fun i => argument_mem hz (r i))
    intro i j hn h
    apply hn
    apply Subtype.ext
    rw [← hr i, ← hr j]
    exact (Submodule.Quotient.eq W).mpr h
  obtain ⟨L,hL⟩ := prescribe hi (fun i => I.mkQ (monomial (r i) 1))
  have hm (m : ι →₀ ℕ) :
      L (exp (argument z m)) = I.mkQ (monomial m 1) := by
    let i : Set.range key := ⟨key m, Set.mem_range_self m⟩
    have hrel : argument z m - u i ∈ W := (Submodule.Quotient.eq W).mp (hr i).symm
    let c : A := ⟨_, mem_W.mp hrel⟩
    have ht : exp (argument z m) = (c : ℂ) * exp (u i) := by
      change _ = exp (_ - _) * _
      rw [exp_sub,div_mul_cancel₀ _ (exp_ne_zero _)]
    have hb : monomial m 1 - monomial (r i) c ∈ I := by
      apply Submodule.subset_span
      refine ⟨m, r i, c, rfl, ?_⟩
      rw [map_sub, argument_eval, argument_eval]
      simpa only [IntermediateField.coe_one, one_mul, sub_eq_zero, u, Function.comp_apply] using ht
    have hc : c • (monomial (r i) (1 : A)) = monomial (r i) c := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [ht]
    change L (c • (exp ∘ u) i) = _
    rw [map_smul, hL, ← map_smul, hc]
    exact ((Submodule.Quotient.eq I).mpr hb).symm
  have hall (p : Poly) : L (aeval (exp ∘ z) p) = I.mkQ p := by
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [argument_eval]
      change L (c • exp (argument z m)) = _
      rw [map_smul,hm,← map_smul,← map_smul, smul_eq_mul,mul_one]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  refine le_antisymm ?_ heasy
  intro p hp
  have he : aeval (exp ∘ z) p = 0 := hp
  apply (Submodule.Quotient.mk_eq_zero I).mp
  rw [← Submodule.mkQ_apply, ← hall, he, map_zero]

end MathLab.ClosedTuples

