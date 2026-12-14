module

public import MathLab.ProfileBase

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

theorem forwards (e : Edge x y) (h : x ∈ rounds i) : y ∈ half i :=
  (Full.follow (K := half i) (fun _ h' => stage_closed h') e).mp
    (exp_stage (N := (rounds i).toSubmodule) h)

theorem backwards (e : Edge x y) (h : y ∈ rounds i) : x ∈ rounds (i+1) :=
  inside_stage (log_both (((rounds_full i).follow e).mpr h))

theorem middle (e : Edge x y) (hx : At x (2*i)) (hy : At y (2*j+1)) :
    j ≤ i ∧ i ≤ j+2 := by
  have hv : 2*j+1 ≤ 2*i+1 := hy.min (by rw [odd_stair]; exact forwards e hx.even)
  have hu : 2*i ≤ 2*(j+2) := hx.min (by
    rw [even_stair]
    exact backwards e (upper j hy.odd))
  omega

variable (hd : Discrepancy)
include hd

/-- A fresh exponent at the half step forces a fresh exponent at the next. -/
theorem upwards (e : Edge x y) (hx : At x (2*i+1)) : At y (2*(i+1)+1) := by
  have h := upper i hx.odd
  apply at_odd (forwards e h)
  exact fun hy => hx.avoids (in_half hd e hx.odd (in_round hd e h hy))

/-- A fresh value at the full step forces the previous term to have
first appeared exactly one full round later. -/
theorem downwards (e : Edge x y) (hy : At y (2*i)) : At x (2*(i+1)) := by
  apply at_even (backwards e hy.even)
  intro hh
  have hx := in_half hd e hh (lower i hy.even)
  cases i with
  | zero => exact bottom hd e hx hy.even
  | succ i => exact hy.avoids_half (in_round hd e hx hy.even)

/-- Local rule stated without any analysis or field theory. -/
def Move (u v : ℕ) : Prop :=
  (u%2=1 ∧ v=u+2) ∨ (v%2=0 ∧ u=v+2) ∨
  (u%2=0 ∧ v%2=1 ∧ (v=u+1 ∨ u=v+1 ∨ u=v+3))

theorem moves (e : Edge x y) (hx : At x i) (hy : At y j) : Move i j := by
  unfold Move
  obtain ⟨a,rfl|rfl⟩ := form i
  · obtain ⟨b,rfl|rfl⟩ := form j
    · have := hx.unique (downwards hd e hy)
      omega
    · have := middle e hx hy
      omega
  · have := hy.unique (upwards hd e hx)
    omega

end MathLab.ElPaths.Levels

