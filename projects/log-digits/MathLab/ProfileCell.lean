module

public import MathLab.ProfileScale

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

variable {u v : ℝ}

/-- When the chosen digit leaves a remainder in the prescribed interval,
it is the greedy digit and that remainder is the greedy successor. -/
theorem decode_cell (hv : seed ≤ v) (hv' : v < seed+1)
    (he : Real.exp u = v + (n+2:ℝ)) : take u = n ∧ rest u = v := by
  have h : take u = n := by
    unfold take
    rw [he,Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
    constructor <;> linarith
  exact ⟨h,by rw [rest,h,he];ring⟩

/-- A small open interval just to the right of any point stays on its
current branch. Its image starts immediately to the right of the old tail. -/
theorem branch (ht : seed ≤ t) (hu : rest t < u) :
    ∃ w : ℝ, t < w ∧ ∀ z : ℝ, t < z → z < w →
      take z = take t ∧ rest t < rest z ∧ rest z < u := by
  let v := min u (seed+1)
  have hv : rest t < v := lt_min hu (step ht).2
  have hp : 0 < v := (seed_spec.1.trans_le (step ht).1).trans hv
  let w := letter (take t) v
  have he : Real.exp w = v + (take t+2:ℝ) := by
    unfold w
    rw [letter,max_eq_left hp.le,Real.exp_log (by positivity)]
  have eq : Real.exp t = rest t + (take t+2:ℝ) := by rw [rest];ring
  refine ⟨w,Real.exp_lt_exp.mp (by rw [he,eq];linarith),?_⟩
  intro z hz hx
  let y := Real.exp z - (take t+2:ℝ)
  have hy : rest t < y := by
    dsimp [y]
    linarith [Real.exp_lt_exp.mpr hz]
  have hy' : y < v := by
    dsimp [y]
    linarith [Real.exp_lt_exp.mpr hx]
  have h := decode_cell (n:=take t) (u:=z) ((step ht).1.trans hy.le)
    (hy'.trans_le (min_le_right _ _)) (by dsimp [y];ring)
  exact ⟨h.1,h.2.symm ▸ hy,h.2.symm ▸ hy'.trans_le (min_le_left _ _)⟩

/-- Conversely, any sufficiently close *larger* successor can be lifted to
the same branch without leaving an arbitrarily small prescribed interval. -/
theorem lift_branch (ht : seed ≤ t) (hu : t < u) :
    ∃ w : ℝ, rest t < w ∧ ∀ z : ℝ, rest t < z → z < w →
      ∃ b : ℝ, t < b ∧ b < u ∧ rest b = z := by
  let w := min (seed+1) (Real.exp u - (take t+2:ℝ))
  have eq : Real.exp t = rest t + (take t+2:ℝ) := by rw [rest];ring
  refine ⟨w,lt_min (step ht).2 (by linarith [Real.exp_lt_exp.mpr hu]),?_⟩
  intro z hz h
  have hp := (step ht).1.trans hz.le
  have e : Real.exp (letter (take t) z) = z + (take t+2:ℝ) := by
    rw [letter,max_eq_left (seed_spec.1.trans_le hp).le,Real.exp_log (by linarith [seed_spec.1,Nat.cast_nonneg (α:=ℝ) (take t)])]
  have hh := h.trans_le (min_le_right _ _)
  exact ⟨letter (take t) z,Real.exp_lt_exp.mp (by rw [eq,e];linarith),Real.exp_lt_exp.mp (by rw [e];linarith),
    (decode_cell hp (h.trans_le (min_le_left _ _)) e).2⟩

end MathLab.ElPaths.Levels

