module

public import MathLab.CycleReturns

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- All branches at all nonzero algebraic inputs, with no convention
for branch numbering. The input belonging to w is w exp(w). -/
def lambert : Set ℂ := {w | w ≠ 0 ∧ IsAlgebraic ℚ (w * exp w)}

theorem one_step {z : ℂ} (h : Step z z) : Returns z :=
  ⟨1, fun _ => z, by decide, rfl, rfl, fun _ _ => h⟩

theorem lambert_return (w : lambert) : Returns (-(w : ℂ)) := by
  apply one_step
  obtain ⟨hn,ha⟩ := w.property
  refine ⟨-((w : ℂ) * exp w)⁻¹, (IsAlgebraic.inv_iff.mpr ha).neg, ?_⟩
  rw [exp_neg]
  have := exp_ne_zero w
  field_simp

section
open MvPolynomial
variable {ι : Type} {x : ι → ℂ}

/-- The substitution X ↦ −X is its own inverse. -/
theorem neg_independent (h : AlgebraicIndependent Liouvillian (fun i => -x i)) :
    AlgebraicIndependent Liouvillian x := by
  let f : ι → MvPolynomial ι Liouvillian := fun i => -X i
  have comp : ∀ p : MvPolynomial ι Liouvillian,
      aeval (fun i => -x i) (aeval f p) = aeval x p ∧ aeval f (aeval f p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp.1, hp.2, hq.1, hq.2, and_self]
    | mul_X p i hp =>
      simp only [map_mul, hp.1, hp.2, aeval_X]
      simp [f]
  apply algebraicIndependent_iff.mpr
  intro p hp
  have he := algebraicIndependent_iff.mp h (aeval f p) ((comp p).1.trans hp)
  exact (comp p).2.symm.trans (by rw [he, map_zero])

end

/-- All distinct Lambert W values at nonzero algebraic inputs are
algebraically independent over the field of Liouvillian numbers. -/
theorem lambert_all (hd : Discrepancy) :
    AlgebraicIndependent Liouvillian (fun w : lambert => (w : ℂ)) := by
  let f (w : lambert) : points := ⟨-(w : ℂ), (lambert_return w).mem⟩
  have hf : Function.Injective f := by
    intro a b he
    have h : -(a : ℂ) = -(b : ℂ) := congrArg Subtype.val he
    exact Subtype.ext (neg_injective h)
  exact neg_independent ((joint hd).comp f hf)

theorem lambert_outside (hd : Discrepancy) {w : ℂ}
    (hn : w ≠ 0) (ha : IsAlgebraic ℚ (w * exp w)) : Transcendental Liouvillian w :=
  (lambert_all hd).transcendental ⟨w, hn, ha⟩

end MathLab.ExpCycle

