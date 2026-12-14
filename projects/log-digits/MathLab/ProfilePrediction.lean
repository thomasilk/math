module

public import MathLab.ProfileCurve

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

variable {w : ℕ → ℂ} {d b : ℕ}

def Tracks (w : ℕ → ℂ) (a : ℕ → ℕ) := ∀ n, Cost (w n) (a n)

theorem Tracks.formula (hd : Discrepancy) (e : ∀ n, Edge (w n) (w (n+1)))
    (h : Tracks w a) : a (a 0) ≤ 2*a 0 ∧ a = curve (a 0) (a (a 0)) := by
  obtain ⟨v,hv,hh⟩ := complete hd e (some_round.mpr ⟨a 0,(h 0).mem⟩)
  have he : a = whole v := funext fun n => (h n).unique (hh n).cost
  rw [he]
  exact unique_curve hv

/-- The degree at the starting position and at position d determine every cost. -/
theorem predict (hd : Discrepancy) (e : ∀ n, Edge (w n) (w (n+1)))
    (h : Cost (w 0) d) (hv : Cost (w d) b) : b ≤ 2*d ∧ Tracks w (curve d b) := by
  obtain ⟨v,hv',hh⟩ := complete hd e (some_round.mpr ⟨d,h.mem⟩)
  have h1 : whole v 0 = d := (hh 0).cost.unique h
  have h2 : whole v d = b := (hh d).cost.unique hv
  have hp := unique_curve hv'
  rw [h1,h2] at hp
  rw [← hp.2]
  exact ⟨hp.1,fun n => (hh n).cost⟩

theorem one_location (hd : Discrepancy) (e : ∀ n, Edge (w n) (w (n+1)))
    (h : Cost (w 0) d) (hv : Cost (w d) b) (n : ℕ) :
    w n ∈ Numbers ↔ n = d ∧ b = 0 :=
  ((predict hd e h hv).2 n).alg.symm.trans curve_zero

theorem exit_round (hd : Discrepancy) (e : ∀ n, Edge (w n) (w (n+1)))
    (h : Cost (w 0) d) (hv : Cost (w d) b) (n : ℕ) :
    w n ∈ rounds d ↔ n ≤ 2*d-b := by
  obtain ⟨hb,hh⟩ := predict hd e h hv
  exact (hh n).le_iff.symm.trans (curve_last hb)

/-- Independence begins as soon as a path leaves the starting round.
The exact index depends on the second measured cost. -/
theorem independence (hd : Discrepancy) (e : ∀ n, Edge (w n) (w (n+1)))
    (h : Cost (w 0) d) (hv : Cost (w d) b) (n : ℕ) :
    AlgebraicIndependent (rounds d) (fun k : ℕ => w (n+k)) ↔ 2*d-b < n := by
  constructor
  · intro hu
    by_contra! hn
    have hw := (exit_round hd e h hv n).mpr hn
    exact hu.transcendental 0 (member_alg hw)
  · intro hn
    have hp := path_of_edges e (some_round.mpr ⟨d,h.mem⟩)
    have hh (k : ℕ) : w (n+k) ∉ stair (2*d) := by
      rw [even_stair,exit_round hd e h hv]
      omega
    let f (k : ℕ) : {i : ℕ // i ∈ (Set.univ : Set ℕ) ∧ w i ∉ stair (2*d)} :=
      ⟨n+k,trivial,hh k⟩
    rw [← even_stair]
    exact (hp.above hd (2*d)).comp f (fun _ _ he => Nat.add_left_cancel (congrArg Subtype.val he))

end MathLab.ElPaths.Levels

