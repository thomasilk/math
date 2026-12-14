module

public import MathLab.ProfileIrrational

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

theorem nums_round (h : x ∈ Numbers) (k : ℕ) : x ∈ rounds k := by
  rw [← even_stair]
  exact nums h _

theorem new_power (hd : Discrepancy) (h : At x (2*j))
    (hx : j = 0 ∨ exp x ∈ rounds (j-1))
    (hr : y ∈ Numbers) (hir : ∀ q : ℚ, y ≠ (q:ℂ)) (hz : z ∈ Numbers)
    (hn : x*y-z ≠ 0) : At (exp (x*y-z)) (2*j+1) := by
  have hm : x*y-z ∈ rounds j :=
    sub_mem (mul_mem h.even (nums_round hr j)) (nums_round hz j)
  have he := exp_edge hn
  apply at_odd (forwards he hm)
  intro he'
  cases j with
  | zero => exact bottom hd he hm he'
  | succ j =>
    obtain ⟨M,hM⟩ := rounds_rigid j
    have hv : x ∉ rounds j := fun ht => h.avoids_half (lower j ht)
    have hv' : exp x ∈ rounds j := hx.resolve_left (by omega)
    exact fresh_exponential hd hM hv hv' (nums_round hr j) hir (nums_round hz j)
      (in_round hd he hm he')

/-- Greedy logarithmic readings supply a positive, nonzero edge at each step. -/
theorem greedy_edge (h : seed ≤ t) : Edge (t:ℂ) (rest t:ℂ) := by
  have hx := fits_greedy h
  exact hx.edges 0

/-- A useful inverse branch, valid whenever the target is already in [seed,2]. -/
def back (t : ℝ) : ℝ := Real.log (t+2)

theorem back_exp (h : seed ≤ t) : Real.exp (back t) = t+2 :=
  Real.exp_log (by linarith [seed_bounds.1])

theorem back_rest (h : seed ≤ t) (hu : t ≤ 2) : rest (back t) = t := by
  have hf : ⌊Real.exp (back t) - 2 - seed⌋₊ = 0 := by
    rw [back_exp h,Nat.floor_eq_zero]
    linarith [seed_bounds.1]
  rw [rest,take,hf,back_exp h]
  push_cast
  ring

theorem back_range (h : seed ≤ t) : seed ≤ back t ∧ back t ≤ t := by
  rw [← Real.exp_le_exp,back_exp h,← Real.exp_le_exp (x := back t),back_exp h]
  have h' := seed_spec.2
  refine ⟨by linarith,?_⟩
  rcases h.eq_or_lt with rfl|hu
  · exact h'.symm.le
  · linarith [exp_sub_lt seed_spec.1 hu]

end MathLab.ElPaths.Levels

