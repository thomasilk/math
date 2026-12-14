module

public import MathLab.ProfilePrefix

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- A valid path through complex exponentials and algebraic correspondences.
Giving the first heights is enough to guarantee that all values are elementary. -/
def Possible (a : ℕ → ℕ) : Prop :=
  ∃ z : ℕ → ℂ, (∀ n, Edge (z n) (z (n+1))) ∧ ∀ n, At (z n) (a n)

theorem GreedyProfile.possible (h : GreedyProfile a) : Possible a := by
  obtain ⟨t,ht,_,he⟩ := h
  exact ⟨_,(fits_greedy ht).edges,he⟩

theorem Possible.local_steps (hd : Discrepancy) (h : Possible a) : Local a := by
  obtain ⟨z,e,f⟩ := h
  exact fun n => moves hd (e n) (f n) (f (n+1))

theorem produce (hd : Discrepancy) (h : Shape a) : GreedyProfile a :=
  (hidden hd h).greedy

theorem hidden_iff (hd : Discrepancy) : Indistinguishable a ↔ Possible a :=
  ⟨fun h => h.greedy.possible,fun h => hidden hd (h.local_steps hd).shape⟩

theorem allowed (hd : Discrepancy) : Possible a ↔ Shape a :=
  ⟨fun h => (h.local_steps hd).shape,fun h => (produce hd h).possible⟩

theorem realized (hd : Discrepancy) : GreedyProfile a ↔ Local a :=
  ⟨fun h => h.possible.local_steps hd,fun h => produce hd h.shape⟩

theorem complete (hd : Discrepancy) {w : ℕ → ℂ}
    (e : ∀ n, Edge (w n) (w (n+1))) (h : w 0 ∈ Liouvillian) :
    ∃ a, Shape a ∧ ∀ n, At (w n) (a n) := by
  have hp := path_of_edges (z:=w) e h
  choose a ha using fun n => At.exists_of (hp.elementary n trivial)
  exact ⟨a,(allowed hd).mp ⟨w,e,ha⟩,ha⟩

end MathLab.ElPaths.Levels

