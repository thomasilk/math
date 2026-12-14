module

public import MathLab.InfoFill
public import MathLab.InfoRectangles

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs
variable {m n p u v w k : ℕ} {b c : Fin m → ℕ}

theorem Plan.flip (h : Plan n p u v b c) : Plan p n v u c b :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem value_flip (w : ℕ) (b c : Fin m → ℕ) : value w c b = value w b c :=
  sum_congr rfl fun i _ => by rw [Nat.mul_comm]

/-- Fix m,n,p possible values on three tracks. Search at most n+p small
arithmetic expressions, one per width and orientation. -/
theorem fast (hw : 0 < w) (hcap : w ≤ n*p) :
    (∃ s : Finset (Fin m × Fin n × Fin p), tracks s u v w ∧ k ≤ s.card) ↔
    (∃ a, a ≤ n ∧ Side p w a ∧ k ≤ candidate m u v w a) ∨
    (∃ a, a ≤ p ∧ Side n w a ∧ k ≤ candidate m v u w a) := by
  rw [exact_plan]
  constructor
  · rintro ⟨b,c,h,he⟩
    rcases cut_exists hw hcap h with ⟨a,ha,hs,hc⟩|⟨a,ha,hs,hc⟩
    · exact Or.inl ⟨a,ha,hs,he.trans (candidate_upper hw h hs hc)⟩
    · rw [← value_flip] at he
      exact Or.inr ⟨a,ha,hs,he.trans (candidate_upper hw h.flip hs hc)⟩
  · rintro (⟨a,ha,hs,hk⟩|⟨a,ha,hs,hk⟩)
    · obtain ⟨b,c,h,e⟩ := candidate_lower hw ha hs m u v
      exact ⟨b,c,h,hk.trans_eq e.symm⟩
    · obtain ⟨c,b,h,e⟩ := candidate_lower hw ha hs m v u
      rw [value_flip] at e
      exact ⟨b,c,h.flip,hk.trans_eq e.symm⟩

/-- Integer implementation, using a scan of the positive eligible widths. -/
def widths (n p w : ℕ) := (range (n+1)).filter fun a => 0 < a ∧ w ≤ a*p

def best (m n p u v w : ℕ) := (widths n p w).sup (candidate m u v w)

def run (m n p u v w : ℕ) :=
  let z := min w (n*p)
  if z = 0 then 0 else max (best m n p u v z) (best m p n v u z)

theorem widths_iff {a : ℕ} : a ∈ widths n p w ↔ a ≤ n ∧ Side p w a := by
  simp [widths,Side]

theorem best_iff (hw : 0 < w) (hcap : w ≤ n*p) :
    k ≤ best m n p u v w ↔ ∃ a, a ≤ n ∧ Side p w a ∧ k ≤ candidate m u v w a := by
  constructor
  · intro h
    have hn : n ∈ widths n p w := widths_iff.mpr ⟨le_rfl,
      Nat.pos_of_ne_zero (by rintro rfl; simp at hcap;omega),hcap⟩
    obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (widths n p w) ⟨n,hn⟩ (candidate m u v w)
    exact ⟨a,(widths_iff.mp ha).1,(widths_iff.mp ha).2,h.trans_eq he⟩
  · rintro ⟨a,ha,hs,he⟩
    exact he.trans (le_sup (f := candidate m u v w) (widths_iff.mpr ⟨ha,hs⟩))

theorem complete :
    (∃ s : Finset (Fin m × Fin n × Fin p), tracks s u v w ∧ k ≤ s.card) ↔
      k ≤ run m n p u v w := by
  have eq (s : Finset (Fin m × Fin n × Fin p)) :
      tracks s u v w ↔ tracks s u v (min w (n*p)) := by
    have hh : (s.image Prod.snd).card ≤ n*p := by simpa using card_le_univ (s.image Prod.snd)
    simp [tracks,hh]
  simp_rw [eq]
  unfold run
  dsimp only
  split
  · rename_i h
    rw [h]
    constructor
    · rintro ⟨s,hs,hk⟩
      have he := hs.2.2
      simp at he
      simpa [he] using hk
    · intro hk
      refine ⟨∅,by simp [tracks,view],by simpa using hk⟩
  · rename_i h
    have hw := Nat.pos_of_ne_zero h
    have hi : min w (n*p) ≤ n*p := min_le_right _ _
    rw [fast hw hi, le_max_iff, best_iff hw hi, best_iff hw (hi.trans_eq (Nat.mul_comm _ _))]

/-- Includes zero budgets and empty alphabets. -/
theorem greatest (m n p u v w : ℕ) :
    IsGreatest {k : ℕ | ∃ s : Finset (Fin m × Fin n × Fin p), tracks s u v w ∧ s.card = k}
      (run m n p u v w) := by
  have h : ∀ s : Finset (Fin m × Fin n × Fin p), tracks s u v w → s.card ≤ run m n p u v w :=
    fun s hs => complete.mp ⟨s,hs,le_rfl⟩
  obtain ⟨s,hs,hk⟩ := complete.mpr (le_refl (run m n p u v w))
  refine ⟨⟨s,hs,le_antisymm (h s hs) hk⟩,?_⟩
  rintro i ⟨t,ht,rfl⟩
  exact h t ht

end Pairs

end MathLab.FiniteInfo

