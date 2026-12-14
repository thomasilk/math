module

public import MathLab.ProfileEdges

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- Descent lasts through position p, then an odd height and permanent ascent. -/
def Turns (a : ℕ → ℕ) : Prop :=
  ∃ p i j : ℕ, j ≤ i ∧ i ≤ j+2 ∧
    (∀ k, k ≤ p → a k = 2*(i+(p-k))) ∧
    (∀ k, a (p+1+k) = 2*(j+k)+1)

def Shape (a : ℕ → ℕ) : Prop :=
  (∃ j : ℕ, ∀ k, a k = 2*(j+k)+1) ∨ Turns a

def Local (a : ℕ → ℕ) := ∀ n, Move (a n) (a (n+1))

theorem Local.shift (h : Local a) : Local (fun n => a (n+1)) :=
  fun n => h (n+1)

theorem Local.rise (h : Local a) (he : a 0 = 2*j+1) (k : ℕ) :
    a k = 2*(j+k)+1 := by
  induction k with
  | zero => exact he
  | succ k ih =>
    have hm := h k
    unfold Move at hm
    omega

theorem Turns.before (he : a 0 = a 1 + 2) (ht : Turns (fun k => a (k+1))) :
    Turns a := by
  obtain ⟨p,i,j,hj,hi,h,k⟩ := ht
  refine ⟨p+1,i,j,hj,hi,?_,?_⟩
  · rintro (_|t) ht
    · have hp : a 1 = 2*(i+(p-0)) := h 0 (by omega)
      omega
    · have hp : a (t+1) = 2*(i+(p-t)) := h t (by omega)
      omega
  · intro t
    rw [show p+1+1+t=p+1+t+1 by omega]
    exact k t

theorem Local.turn (h : Local a) (he : a 0 = 2*i) : Turns a := by
  induction i generalizing a with
  | zero =>
    have hm : Move (a 0) (a 1) := h 0
    unfold Move at hm
    have ho : a 1 = 2*0+1 := by omega
    refine ⟨0,0,0,le_rfl,by omega,by intro k hk;rw [show k=0 by omega];omega,?_⟩
    intro k
    rw [show 0+1+k=k+1 by omega]
    exact h.shift.rise ho k
  | succ i ih =>
    have hm : Move (a 0) (a 1) := h 0
    unfold Move at hm
    obtain ⟨j,hj|hj⟩ := form (a 1)
    · exact Turns.before (by omega) (ih h.shift (by change a 1 = _;omega))
    · refine ⟨0,i+1,j,by omega,by omega,by intro k hk;rw [show k=0 by omega];omega,?_⟩
      intro k
      rw [show 0+1+k=k+1 by omega]
      exact h.shift.rise hj k

theorem Local.shape (h : Local a) : Shape a := by
  obtain ⟨j,hj|hj⟩ := form (a 0)
  · exact .inr (h.turn hj)
  · exact .inl ⟨j,h.rise hj⟩

theorem Shape.local_steps (h : Shape a) : Local a := by
  intro n
  unfold Move
  rcases h with ⟨j,h⟩|⟨p,i,j,hj,hi,h,k⟩
  · rw [h,h]
    omega
  · rcases lt_trichotomy n p with hn|rfl|hn
    · rw [h n hn.le,h (n+1) hn]
      omega
    · rw [h n le_rfl,show a (n+1) = _ from k 0]
      omega
    · have f (t : ℕ) (ht : p < t) :
          a t = 2*(j+(t-(p+1)))+1 := by
        simpa only [show p+1+(t-(p+1))=t by omega] using k (t-(p+1))
      rw [f n hn,f (n+1) (by omega)]
      omega

end MathLab.ElPaths.Levels

