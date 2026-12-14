module

public import MathLab.ProfileShape

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

theorem nums (hx : x ∈ Numbers) (k : ℕ) : x ∈ stair k :=
  (start hx).le (Nat.zero_le _)

theorem rationals (K : IntermediateField ℚ ℂ) (q : ℚ) : (q:ℂ) ∈ K :=
  K.algebraMap_mem q

theorem exp_edge (hx : x ≠ 0) : Edge x (exp x) :=
  Edge.of_poly (p := Polynomial.X) hx (exp_ne_zero _) (by simp) (by simp)

theorem At.add_low (h : At x n) (hl : y ∈ stair (n-1)) : At (x+y) n := by
  apply At.next (add_mem h.mem (stair_mono (by omega : n-1 ≤ n) hl))
  rintro k rfl h'
  have hy : y ∈ stair k := by simpa using hl
  have hh := sub_mem h' hy
  rw [add_sub_cancel_right] at hh
  exact h.earlier (by omega) hh

theorem At.sub_low (h : At x n) (hl : y ∈ stair (n-1)) : At (x-y) n := by
  rw [sub_eq_add_neg]
  exact h.add_low (neg_mem hl)

theorem At.mul_low (h : At x n) (hl : y ∈ stair (n-1)) (hn : y ≠ 0) : At (x*y) n := by
  apply At.next (mul_mem h.mem (stair_mono (by omega : n-1 ≤ n) hl))
  rintro k rfl h'
  have hy : y ∈ stair k := by simpa using hl
  have hh := (stair k).div_mem h' hy
  rw [mul_div_cancel_right₀ _ hn] at hh
  exact h.earlier (by omega) hh

theorem At.scale (h : At x (2*i+1)) (hl : y ∈ rounds i) (hn : y ≠ 0) :
    At (x*y) (2*i+1) :=
  h.mul_low (by simpa only [Nat.add_sub_cancel,even_stair] using hl) hn

theorem At.follows (h : At (exp x) n) (e : Edge x y) : At y n :=
  h.eqv fun k => (stair_full k).follow e

theorem At.precedes (h : At y n) (e : Edge x y) : At (exp x) n :=
  h.eqv fun k => ((stair_full k).follow e).symm

end MathLab.ElPaths.Levels

