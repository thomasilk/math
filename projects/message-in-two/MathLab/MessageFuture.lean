module

public import MathLab.MessageDelay

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


variable {B : ℕ}

/-- At a causal encoder's present state every constant continuation must
remain possible. Changing the future does not affect the present state. -/
theorem all_options (h : Delay m B 0) (ha : ∀ i, a i < m) :
    ∃ b x, Fits b x ∧ x 0 = 2 ∧ Carries m a b ∧ (∀ i, b i ≤ B) ∧
      ∀ n, R (m-1) ≤ x n ∧ x n ≤ R (B+1-m) := by
  obtain ⟨f,hf,hs⟩ := h
  obtain ⟨⟨x,hx,e⟩,hc,hb⟩ := hf a ha
  have hm : 0 < m := Nat.zero_lt_of_lt (ha 0)
  refine ⟨f a,x,hx,e,hc,hb,?_⟩
  intro n
  have change_tail (r : ℕ) (hr : r < m) :
      ∃ d y, Fits d y ∧ y 0 = x n ∧ (∀ i, d i ≤ B) ∧ ∀ i, d i%m = r := by
    let c := fun i => if i < n then a i else r
    have cv : ∀ i, c i < m := by
      intro i
      dsimp [c]
      split <;> [exact ha i;exact hr]
    obtain ⟨⟨y,hy,ey⟩,hc',hb'⟩ := hf c cv
    have he : y n = x n := agree hy hx (ey.trans e.symm) n (by
      intro i hi
      apply hs c a cv ha i
      intro j hj
      exact ite_eq_left (by omega))
    refine ⟨_,_,suffix hy n,he,fun j => hb' (n+j),fun i => (hc' (n+i)).trans ?_⟩
    exact ite_eq_right (by omega)
  constructor
  · obtain ⟨d,y,hy,ey,_,hd⟩ := change_tail (m-1) (by omega)
    rw [← ey]
    exact mono (R_full _) hy (fun i => (hd i).symm.le.trans (Nat.mod_le _ _)) 0
  · obtain ⟨d,y,hy,ey,hB,hd⟩ := change_tail ((B+1-m)%m) (Nat.mod_lt _ hm)
    rw [← ey]
    exact mono hy (R_full _) (fun i => at_most (hB i) (hd i)) 0

/-- A finite branch test excludes every causal encoder. -/
theorem no_causal {A C : ℕ} (hm : 0 < m) (l : grid A ≤ R (m-1))
    (u : R (B+1-m) ≤ grid C) (w : List ℕ) (hw : ∀ a ∈ w, a < m)
    (bad : ruledOut m B A C A C w (q 2000) (q 2000) = true) : ¬ Delay m B 0 := by
  intro h
  obtain ⟨b,x,hx,e,hc,hb,hy⟩ := all_options h (pad_lt hm w hw)
  have hs (n : ℕ) : Box A C (x n) := ⟨l.trans (hy n).1,(hy n).2.trans u⟩
  have hi : Box (q 2000) (q 2000) (x 0) := by simp [Box,e,two_point]
  exact cannot_eliminate w hx hb hc hi hs (hs _) bad

end MathLab.LogCode.Residue

