module

public import MathLab.MessagePlans
public import MathLab.MessageObstructions

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

/-- Even without a message constraint the smallest possible cap is 5. -/
theorem exclude4 : ¬ Unlimited 1 4 := by
  exact no_method (by decide) (by decide)
    (below (q 1146) _ (by decide +kernel)) (above (q 2091) _ (by decide +kernel))
    (below (q 1146) _ (by decide +kernel)) (above (q 2091) _ (by decide +kernel))
    (List.replicate 30 0) (by decide) (by decide +kernel)

theorem cap5 : Delay 1 5 0 := by
  have h : Tests 1 5 (fun _ => q 1147) (fun _ => 5) := by
    unfold Tests
    decide +kernel
  exact h.encoder (.inr (by intros; rfl))

end MathLab.LogCode.Residue

