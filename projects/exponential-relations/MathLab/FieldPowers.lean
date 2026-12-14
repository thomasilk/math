module

public import MathLab.FieldShadow

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open Polynomial
variable {t : ℂ}

/-- For each non-elementary t with exp t in A, the entire sequence
exp(t²), exp(t³), ... is algebraically independent *over A*. -/
theorem powers (hd : Discrepancy) (ht : t ∈ W) (hn : t ∉ Liouvillian) :
    AlgebraicIndependent A (fun n : ℕ => exp (t ^ (n + 2))) := by
  apply exponential_independent hd (z := fun n : ℕ => t ^ (n + 2))
    (fun n => pow_mem (W_mem_A ht) (n+2))
  rw [independentMod_iff]
  intro T m hm j hj
  let p : Polynomial Liouvillian := ∑ i ∈ T, m i • X ^ (i + 2)
  have he : exp (aeval t p) ∈ A := by
    unfold p
    simp only [map_sum,map_zsmul,map_pow,aeval_X]
    exact hm
  obtain ⟨c,q,hq⟩ := (polynomial_iff hd ht hn p).mp he
  have hc := congrArg (fun P : Polynomial Liouvillian => P.coeff (j+2)) hq
  have hs : (p.coeff (j+2)) = (m j : Liouvillian) := by
    unfold p
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro k _ hne
      simp [coeff_X_pow,Ne.symm hne]
  change p.coeff _ = _ at hc
  rw [hs] at hc
  simpa [coeff_add,coeff_C,coeff_C_mul,coeff_X] using hc

/-- Two membership tests recover the small field from the large field. -/
theorem two_tests (hd : Discrepancy) (t : ℂ) :
    t ∈ Liouvillian ↔ exp t ∈ A ∧ exp (t^2) ∈ A := by
  constructor
  · intro ht
    exact ⟨elementary_W ht, elementary_W (Liouvillian.pow_mem ht 2)⟩
  · rintro ⟨ht,hu⟩
    by_contra hn
    exact (powers hd ht hn).transcendental 0 (member_alg hu)

end MathLab.ClosedTuples

