import MathLab.FiniteDisks
import MathLab.SharpRate

/-!
Sharp finite-value classification. There is no assumption on the
upper limit of n ‖T^n‖^(1/n).
-/
noncomputable section
namespace MathLab
open Topology Set Filter Complex Polynomial
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

theorem lowerRate.slope (h : lowerRate T ≠ ⊤)
    (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ) {P : ℂ[X]} (hp : P ≠ 0) {a : ℂ}
    (he : ∀ z, response T φ x z - c = P.eval z * exp (a*z)) :
    Real.exp 1 * ‖a‖ ≤ (lowerRate T).toReal := by
  by_contra! hlt
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at hlt
    exact hlt.not_ge ENNReal.toReal_nonneg
  have hpos := norm_pos_iff.mpr ha
  have hs : ‖a‖⁻¹ * (lowerRate T).toReal < Real.exp 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_lt_iff₀ hpos).mpr hlt
  have hu := lowerRate.scaled h φ x c (by positivity) hs
  rw [funext he] at hu
  exact hu.no_factor P a ha hp

/-- At any value taken only finitely many times, the whole function
has a polynomial-exponential representation with a sharp slope bound. -/
theorem lowerRate.finite_value (h : lowerRate T ≠ ⊤) (φ : H →L[ℂ] ℂ) (x : H)
    (c : ℂ) (hfin : {z | response T φ x z = c}.Finite) :
    ∃ (P : ℂ[X]) (a : ℂ), P ≠ 0 ∧ Real.exp 1 * ‖a‖ ≤ (lowerRate T).toReal ∧
      ∀ z, response T φ x z - c = P.eval z * exp (a*z) := by
  have ht := lowerRate.finite_quasi h
  have hd := (ht.response_diff φ x).sub (differentiable_const c)
  obtain ⟨P, a, he⟩ := (lowerRate.finite_thin h φ x c).factor_of_cover hd hfin
    (fun z hz => sub_eq_zero.mp hz)
  have hp : P ≠ 0 := by
    intro hzero
    have hu : (Set.univ : Set ℂ).Finite := by
      apply hfin.subset
      intro z _
      exact sub_eq_zero.mp (by simpa only [hzero, eval_zero, zero_mul] using he z)
    exact Set.infinite_univ hu
  exact ⟨P, a, hp, lowerRate.slope h φ x c hp he, he⟩

/-- A nonzero omitted value forces the precise exponential form. -/
theorem lowerRate.omitted (h : lowerRate T ≠ ⊤) (φ : H →L[ℂ] ℂ) (x : H)
    {c : ℂ} (hc : c ≠ 0) (hn : ∀ z, response T φ x z ≠ c) :
    ∃ a : ℂ, Real.exp 1 * ‖a‖ ≤ (lowerRate T).toReal ∧
      ∀ z, response T φ x z = c * (1 - exp (a*z)) := by
  have ht := lowerRate.finite_quasi h
  have hd := (ht.response_diff φ x).sub (differentiable_const c)
  obtain ⟨a, he⟩ := (lowerRate.finite_thin h φ x c).zero_free hd
    (fun z => sub_ne_zero.mpr (hn z))
  have hg (z : ℂ) : response T φ x z - c = (C (-c)).eval z * exp (a*z) := by
    simpa [response] using he z
  refine ⟨a, lowerRate.slope h φ x c (by simp [hc]) hg, fun z => ?_⟩
  have hb := hg z
  rw [eval_C] at hb
  linear_combination hb

#print axioms lowerRate.finite_value
end MathLab
