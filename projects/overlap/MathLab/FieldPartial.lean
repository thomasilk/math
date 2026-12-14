module

public import MathLab.FieldGround
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open MvPolynomial Finsupp

variable {ι : Type} {z : ι → ℂ} {B : IntermediateField ℚ ℂ}

/-- For each finite set of coefficients, fix these coefficients while prescribing
arbitrary derivatives on the tuple. -/
def Free (B : IntermediateField ℚ ℂ) (z : ι → ℂ) : Prop :=
  ∀ (T : Finset B) (v : ι → ℂ), ∃ d : Delta,
    (∀ a ∈ T, d (a : ℂ) = 0) ∧ ∀ i, d (z i) = v i

local notation "Poly" => MvPolynomial ι B

theorem finite_coefficients [DecidableEq ι] (z : ι → ℂ) (i : ι) (p : Poly) :
    ∃ T : Finset B, ∀ d : Delta, (∀ a ∈ T, d (a : ℂ) = 0) →
      (∀ j, d (z j) = if i = j then 1 else 0) →
        d (aeval z p) = aeval z (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨{a}, fun d h _ => ?_⟩
    rw [aeval_C, pderiv_C, map_zero]
    exact h a (Finset.mem_singleton_self _)
  | add p q hp hq =>
    obtain ⟨T,e⟩ := hp
    obtain ⟨U,r⟩ := hq
    refine ⟨T ∪ U, fun d h hv => ?_⟩
    rw [map_add, map_add, e d (fun a ha => h a (Finset.mem_union_left _ ha)) hv,
      r d (fun a ha => h a (Finset.mem_union_right _ ha)) hv, map_add, map_add]
  | mul_X p j hp =>
    obtain ⟨T,e⟩ := hp
    refine ⟨T, fun d h hv => ?_⟩
    rw [map_mul, aeval_X, d.leibniz, hv, e d h hv, pderiv_mul, pderiv_X]
    by_cases hij : i = j
    · simp [hij, smul_eq_mul, mul_comm, add_comm]
    · simp [hij, Ne.symm hij, smul_eq_mul, mul_comm]

theorem Free.relation (h : Free B z) {p : Poly} (hp : aeval z p = 0) (i : ι) :
    aeval z (pderiv i p) = 0 := by
  classical
  obtain ⟨T,r⟩ := finite_coefficients z i p
  obtain ⟨d,hc,hv⟩ := h T (fun j => if i = j then 1 else 0)
  rw [← r d hc hv, hp, map_zero]

/-- Every equation would give equations of strictly smaller degree. -/
theorem Free.independent (h : Free B z) : AlgebraicIndependent B z := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  suffices aux : ∀ n : ℕ, ∀ P : Poly, aeval z P = 0 →
      (∀ d ∈ P.support, (d.sum fun _ e => e) < n) → P = 0 by
    exact aux (p.totalDegree + 1) p hp fun _ hd => Nat.lt_succ_iff.mpr (le_totalDegree hd)
  intro n
  induction n with
  | zero =>
    intro P _ hd
    apply MvPolynomial.ext
    intro d
    change P.coeff d = 0
    by_contra hn
    exact Nat.not_lt_zero _ (hd d (MvPolynomial.mem_support_iff.mpr hn))
  | succ n ih =>
    intro P he hdegree
    have dP (i : ι) : pderiv i P = 0 := by
      apply ih _ (h.relation he i)
      intro d hmem
      rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hmem
      have hh := hdegree _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmem))
      rw [sum_add_index' (by simp) (by simp), sum_single_index (by simp)] at hh
      omega
    have ec : P = C (P.coeff 0) := by
      apply MvPolynomial.ext
      intro d
      by_cases h0 : d = 0
      · simp [h0]
      simp only [coeff_C, Ne.symm h0, ite_false]
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra! h0'
        exact h0 (Finsupp.ext h0')
      have hi' : Finsupp.single i 1 ≤ d := single_le_iff.mpr (Nat.pos_of_ne_zero hi)
      have hd' := congrArg (fun Q : Poly => Q.coeff (d - Finsupp.single i 1)) (dP i)
      change (pderiv i P).coeff (d - Finsupp.single i 1) = 0 at hd'
      rw [coeff_pderiv, tsub_add_cancel_of_le hi'] at hd'
      exact (mul_eq_zero.mp hd').resolve_right (by
        rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    rw [ec] at he ⊢
    rw [aeval_C] at he
    rw [(map_eq_zero_iff _ (algebraMap B ℂ).injective).mp he, map_zero]



end MathLab.ClosedTuples

