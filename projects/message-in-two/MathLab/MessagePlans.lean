module

public import MathLab.MessageEncoder

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem cap29 : Delay 2 29 0 := by
  have h : Tests 2 29 (fun _ => q 1506) (fun _ => 14) := by
    unfold Tests
    decide +kernel
  exact h.encoder (.inr (by intros; rfl))

theorem cap110 : Delay 3 110 1 := by
  have h : Tests 3 110 (fun i => if i = 2 then q 1750 else q 1600) (fun _ => 36) := by
    unfold Tests
    decide +kernel
  exact h.encoder (.inl (by decide))

theorem cap111 : Delay 3 111 0 := by
  have h : Tests 3 111 (fun _ => q 1750) (fun i => if i = 0 then 37 else 36) := by
    unfold Tests
    decide +kernel
  exact h.encoder (.inr (by intros; rfl))

theorem cap371 : Delay 4 371 1 := by
  have h : Tests 4 371 (fun i => if i = 3 then q 1937 else q 1900) (fun _ => 92) := by
    unfold Tests
    decide +kernel
  exact h.encoder (.inl (by decide))

theorem cap374 : Delay 4 374 0 := by
  have h : Tests 4 374 (fun _ => q 1937) (fun i => if i = 3 then 92 else 93) := by
    unfold Tests
    decide +kernel
  exact h.encoder (.inr (by intros; rfl))

end MathLab.LogCode.Residue

