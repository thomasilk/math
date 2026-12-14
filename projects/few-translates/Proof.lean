import Questions
import MathLab.FrameFill
import MathLab.FrameOptimal

namespace Proof
open MathLab.Fill

private theorem eq_missed {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] (p : ι → ℝ) (X : ι → Module.End ℂ E)
    (V : Submodule ℂ E) (t : ℕ) :
    Questions.missed p X V t = missed p X V t := by
  induction t generalizing V with
  | zero => rfl
  | succ t ih => simp only [Questions.missed, missed, ih]

theorem residual : Questions.Residual := by
  intro E ι _ _ _ _ p X hp hn hx V t
  rw [eq_missed]
  exact spectral_miss_from hp hn hx V t

theorem coverage : Questions.Coverage := by
  intro E ι _ _ _ _ p X hp hn hx hy ha hb t
  rw [eq_missed]
  exact MathLab.Fill.coverage hp hn hx hy ha hb t

theorem selection : Questions.Selection := by
  intro E ι _ _ _ _ p X hp hn hx hy ha hb t
  exact coverage_subset hp hn hx hy ha hb t

theorem translations : Questions.Translations := by
  intro S T Γ _ _ _ _ _ _ _ _ ρ P B hρ hP hcomm D ε t hD hn hε hε' hl hu
  exact translates hρ hP hcomm hD hn hε hε' (B := B) hl hu (t := t) le_rfl

theorem fill : Questions.Fill := by
  intro S T Γ _ _ _ _ _ _ _ _ ρ P B hρ hP hcomm b R hb hD hn hR hl hu
  exact MathLab.Fill.fill hρ hP hcomm (B := B) hb R hD hn hR hl hu

theorem optimal_loss : Questions.OptimalLoss :=
  Stars.optimal_loss

theorem optimal_budget : Questions.OptimalBudget :=
  Stars.optimal_budget

#print axioms Proof.residual
#print axioms Proof.coverage
#print axioms Proof.selection
#print axioms Proof.translations
#print axioms Proof.fill
#print axioms Proof.optimal_loss
#print axioms Proof.optimal_budget

end Proof

