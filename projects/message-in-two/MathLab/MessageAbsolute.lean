module

public import MathLab.MessageFuture

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


variable {B : ℕ}

theorem pad_end (r : ℕ) (w : List ℕ) (i : ℕ) : pad r w (w.length+i) = r := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,Nat.succ_add]
    exact ih

/-- Exclude even a method that knows the entire message in advance.
The last symbol of the alphabet is repeated forever after the displayed word. -/
theorem no_method {A C E F : ℕ} (hm : 0 < m)
    (hr : (B+1-m)%m = m-1)
    (lo : grid A ≤ R 0) (hi : R B ≤ grid C)
    (l : grid E ≤ R (m-1)) (u : R (B+1-m) ≤ grid F)
    (w : List ℕ) (hw : ∀ a ∈ w, a < m)
    (bad : ruledOut m B A C E F w (q 2000) (q 2000) = true) :
    ¬ Unlimited m B := by
  intro h
  obtain ⟨b,⟨x,hx,e⟩,hc,hb⟩ := h _ (pad_lt (show m-1 < m by omega) w hw)
  have hs (n : ℕ) : Box A C (x n) :=
    ⟨lo.trans (mono (R_full 0) hx (fun i => Nat.zero_le _) n),
      (mono hx (R_full B) hb n).trans hi⟩
  have hi' : Box (q 2000) (q 2000) (x 0) := by simp [Box,e,two_point]
  have ht (i : ℕ) : b (w.length+i)%m = m-1 :=
    (hc _).trans (pad_end _ _ _)
  have he : Box E F (x w.length) := by
    have hy := suffix hx w.length
    exact ⟨l.trans (mono (R_full _) hy
      (fun i => (ht i).symm.le.trans (Nat.mod_le _ _)) 0),
      (mono hy (R_full _) (fun i => at_most (hb _) ((ht i).trans hr.symm)) 0).trans u⟩
  exact cannot_eliminate w hx hb hc hi' hs he bad

theorem below (l k : ℕ) (ok : 0 < l ∧ l < K ∧ expHi l ≤ l + P*(k+2)) :
    grid l ≤ R k := by
  obtain ⟨lp,hk,e⟩ := ok
  have h := (expHi_ok _ hk).trans (grid_le.mpr e)
  rw [grid_add,grid_mul] at h
  push_cast at h
  exact (le_R _ (grid_pos lp)).mpr (by linarith)

theorem above (h k : ℕ) (ok : 0 < h ∧ h + P*(k+2) ≤ expLo h) :
    R k ≤ grid h := by
  obtain ⟨hp,e⟩ := ok
  have he := (grid_le.mpr e).trans (expLo_ok _)
  rw [grid_add,grid_mul] at he
  push_cast at he
  exact (R_le _ (grid_pos hp)).mpr (by linarith)

end MathLab.LogCode.Residue

