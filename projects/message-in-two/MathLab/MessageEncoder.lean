module

public import MathLab.MessageInvariant

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


variable {B δ n : ℕ} {L k : ℕ → ℕ}

theorem Tests.admits (h : Tests m B L k) (ha : ∀ n, a n < m) :
    Admits m B a (send m L k a) := by
  refine ⟨⟨cursor m L k a,⟨⟨2+m,?_⟩,?_⟩,rfl⟩,
    fun n => give_mod (ha n) _ _ _,?_⟩
  · intro n
    have hu := (h.start (ha n)).1
    exact (h.safe ha n).2.trans (by linarith)
  · intro n
    have hp : 0 < grid (L (a (n+1))) :=
      grid_pos (h.at_pair (ha (n+1)) (ha (n+1))).1
    have hn := hp.le.trans (h.safe ha (n+1)).1
    rw [letter,max_eq_left hn,cursor,send]
    rw [sub_add_cancel,Real.log_exp]
  · intro n
    exact (give_cap _ _ _ _ _).trans (h.at_pair (ha n) (ha n)).2.2.2.1

theorem cursor_prefix (h : ∀ i, i ≤ n → a i = b i) :
    cursor m L k a n = cursor m L k b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cursor,cursor]
    rw [ih (fun i hi => h i (by omega)),h n (by omega),h (n+1) le_rfl]

/-- With a constant interval the formula needs no future input at all. -/
theorem Tests.encoder (h : Tests m B L k)
    (hd : 0 < δ ∨ ∀ i j, i < m → j < m → L i = L j) : Delay m B δ := by
  refine ⟨send m L k,fun _ ha => h.admits ha,?_⟩
  intro a b ha hb n hn
  have eq : L (a (n+1)) = L (b (n+1)) := by
    rcases hd with hd|hd
    · rw [hn (n+1) (by omega)]
    · exact hd _ _ (ha _) (hb _)
  rw [send,send,cursor_prefix (fun i hi => hn i (by omega)),hn n (by omega),eq]

end MathLab.LogCode.Residue

