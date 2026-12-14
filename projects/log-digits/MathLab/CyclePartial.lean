module

public import MathLab.CycleElementary
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

open MvPolynomial Finsupp

variable {ι : Type} [Finite ι] {z : ι → ℂ}
local notation "Poly" => MvPolynomial ι Liouvillian

namespace Coordinates
variable [DecidableEq ι] (c : Coordinates z) (hd : Discrepancy)
include c hd

/-- Adjoin enough constants to freeze all coefficients of one polynomial. Then
differentiation in one coordinate computes the corresponding formal partial. -/
theorem partial_chain (i : ι) (p : Poly) (K : Set ℂ) (g : Good z K) :
    ∃ L, Good z L ∧ K ⊆ L ∧ ∀ d : Delta, (∀ a ∈ L, d a = 0) →
      (∀ j, d (z j) = if i = j then 1 else 0) →
        d (aeval z p) = aeval z (pderiv i p) := by
  induction p using MvPolynomial.induction_on generalizing K with
  | C a =>
    have h : Available z (a : ℂ) := c.constants hd a.property
    obtain ⟨L, u, b, e⟩ := h K g
    refine ⟨L, u, b, fun d h _ => ?_⟩
    rw [aeval_C, pderiv_C, map_zero]
    exact h _ e
  | add p q hp hq =>
    obtain ⟨L, u, b, e⟩ := hp K g
    obtain ⟨M, v, f, r⟩ := hq L u
    refine ⟨M, v, b.trans f, fun d h hv => ?_⟩
    rw [map_add, map_add, e d (fun a ha => h a (f ha)) hv, r d h hv, map_add, map_add]
  | mul_X p j hp =>
    obtain ⟨L, u, b, e⟩ := hp K g
    refine ⟨L, u, b, fun d h hv => ?_⟩
    rw [map_mul, aeval_X, d.leibniz, hv, e d h hv, pderiv_mul, pderiv_X]
    by_cases hij : i = j
    · simp [hij, smul_eq_mul, mul_comm, add_comm]
    · simp [hij, Ne.symm hij, smul_eq_mul, mul_comm]

theorem partial_relation {p : Poly} (hp : aeval z p = 0) (i : ι) :
    aeval z (pderiv i p) = 0 := by
  classical
  obtain ⟨L, u, _, h⟩ := c.partial_chain hd i p ∅ (c.empty)
  obtain ⟨d, hc, hv⟩ := u.assign (fun j => if i = j then 1 else 0)
  rw [← h d hc hv, hp, map_zero]

/-- Every equation would give equations of strictly smaller degree. -/
theorem independent : AlgebraicIndependent Liouvillian z := by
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
      apply ih _ (c.partial_relation hd he i)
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
    rw [(map_eq_zero_iff _ (algebraMap Liouvillian ℂ).injective).mp he, map_zero]


end Coordinates

end MathLab.ExpCycle

