module

public import MathLab.ProfilePrediction

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

variable {d b : ℕ}

/-- A profile arising from any complex path with algebraic correspondences. -/
def CanOccur (a : ℕ → ℕ) :=
  ∃ w : ℕ → ℂ, (∀ n, Edge (w n) (w (n+1))) ∧ Tracks w a

/-- The profile can occur arbitrarily close on the right, while matching
an arbitrarily long given greedy prefix. -/
def Everywhere (a : ℕ → ℕ) :=
  ∀ t u : ℝ, seed ≤ t → t < u → ∀ N : ℕ,
    ∃ v : ℝ, t < v ∧ v < u ∧
      (∀ i < N, greedy v i = greedy t i) ∧ Tracks (fun n => (orbit v n:ℂ)) a

theorem everywhere (hd : Discrepancy) (hb : b ≤ 2*d) : Everywhere (curve d b) := by
  obtain ⟨p,hp,hq⟩ := attain hb
  intro t u ht hu N
  obtain ⟨v,hl,hv,hg,he⟩ := hidden hd hp t u ht hu N
  rw [← hq]
  exact ⟨v,hl,hv,hg,fun n => (he n).cost⟩

theorem Everywhere.possible (h : Everywhere a) : CanOccur a := by
  obtain ⟨v,hl,_,_,he⟩ := h seed 2 le_rfl (by linarith [seed_bounds.2]) 0
  exact ⟨_,(fits_greedy hl.le).edges,he⟩

theorem CanOccur.formula (hd : Discrepancy) (h : CanOccur a) :
    a (a 0) ≤ 2*a 0 ∧ a = curve (a 0) (a (a 0)) := by
  obtain ⟨w,e,f⟩ := h
  exact f.formula hd e

theorem exact_profiles (hd : Discrepancy) :
    CanOccur a ↔ ∃ d b, b ≤ 2*d ∧ a = curve d b := by
  constructor
  · intro h
    exact ⟨_,_,h.formula hd⟩
  · rintro ⟨d,b,hb,rfl⟩
    exact (everywhere hd hb).possible

theorem exact_dense (hd : Discrepancy) : CanOccur a ↔ Everywhere a := by
  refine ⟨fun h => ?_,Everywhere.possible⟩
  obtain ⟨hb,he⟩ := h.formula hd
  rw [he]
  exact everywhere hd hb

end MathLab.ElPaths.Levels

