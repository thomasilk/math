module

public import MathLab.WaveGeometry

/-! A common distance scale, with no requirement that two edges use
the same order or even the same algebraic twist. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

variable {c : ℂ}

def admissible (c : ℂ) : Set ℝ :=
  {r | 0 < r ∧ ∃ n : ℕ, 0 < n ∧ Resonates n (c*r)}

theorem positive_mix (hd : Discrepancy) (hc : c ≠ 0) :
    AlgebraicIndependent Liouvillian (fun r : admissible c => c*r.val) := by
  obtain ⟨f,h⟩ := Classical.axiomOfChoice (fun i : admissible c => i.property.2)
  apply independent (n := f) hd (fun i => (h i).2) (fun i => (h i).1)
  intro i j he
  change c * (i.val:ℂ) = c * (j.val:ℂ) ∨ c * (i.val:ℂ) = -(c * (j.val:ℂ)) at he
  rcases he with he|he
  · exact Subtype.ext (ofReal_injective (mul_left_cancel₀ hc he))
  · rw [← mul_neg,← ofReal_neg] at he
    have hu := ofReal_injective (mul_left_cancel₀ hc he)
    exact (ne_of_gt (lt_trans (neg_neg_of_pos j.property.1) i.property.1) hu).elim

theorem point_bound (hd : Discrepancy) (hc : c ≠ 0)
    {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (w : ι → E)
    (hw : ∀ i j, i ≠ j → ‖w i - w j‖ ∈ admissible c) :
    Fintype.card ι ≤ Module.finrank ℝ E + 1 := by
  have h := (positive_mix hd hc).restrictScalars (algebraMap ℚ Liouvillian).injective
  apply independent_distances (w := w) (c := c) h
  exact fun i j he => ⟨⟨_, hw i j he⟩,rfl⟩

end MathLab.Waves

