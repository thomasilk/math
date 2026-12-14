module

public import MathLab.MessageGrid

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- Closed real interval with integer endpoints in units of 10⁻²⁴. -/
def Box (l h : ℕ) (x : ℝ) := grid l ≤ x ∧ x ≤ grid h

variable {l h u v d : ℕ}

theorem Box.compatible (hx : Box l h s) (hy : Box u v s) :
    h < u ∨ v < l → False :=
  (fun off => off.elim (not_lt.mpr (grid_le.mp (hy.1.trans hx.2)))
    (not_lt.mpr (grid_le.mp (hx.1.trans hy.2))))

theorem down (ht : 0 ≤ t) (h : grid l ≤ t + d) : grid (l-P*d) ≤ t := by
  rcases le_total (P*d) l with hu|hu
  · have he := grid_add (l-P*d) (P*d)
    rw [Nat.sub_add_cancel hu,grid_mul] at he
    linarith
  · rw [Nat.sub_eq_zero_of_le hu,grid,Nat.cast_zero,zero_div]
    exact ht

theorem up (h : t + d ≤ grid l) : t ≤ grid (l-P*d) := by
  have h1 := grid_le.mpr (show l ≤ (l-P*d)+P*d by omega)
  rw [grid_add,grid_mul] at h1
  linarith

theorem shift (hx : Fits b x) (hb : Box l h (x 0)) (hk : h < K) :
    Box (expLo l-P*(b 0+2)) (expHi h-P*(b 0+2)) (x 1) := by
  constructor
  · apply down (hx.pos 1).le
    push_cast
    rw [← hx.exp 0]
    exact (expLo_ok _).trans (Real.exp_le_exp.mpr hb.1)
  · apply up
    push_cast
    rw [← hx.exp 0]
    exact (Real.exp_le_exp.mpr hb.2).trans (expHi_ok _ hk)

/-- Endpoints for the fixed point of a constant reading. -/
theorem R_bounds (k l h : ℕ) (ok : 0 < l ∧ 0 < h ∧ l < K ∧
    expHi l ≤ l + P*(k+2) ∧ h + P*(k+2) ≤ expLo h) : Box l h (R k) := by
  obtain ⟨lp,hp,hk,e1,e2⟩ := ok
  have h1 := (expHi_ok _ hk).trans (grid_le.mpr e1)
  have h2 := (grid_le.mpr e2).trans (expLo_ok _)
  rw [grid_add,grid_mul] at h1 h2
  push_cast at h1 h2
  exact ⟨(le_R _ (grid_pos lp)).mpr (by linarith),(R_le _ (grid_pos hp)).mpr (by linarith)⟩

/-- Thousandths, expressed on the much finer internal grid. -/
def q (n : ℕ) := n*10^21
theorem two_point : grid (q 2000) = 2 := by
  have he : q 2000 = P*2 := by decide +kernel
  rw [he,grid_mul]
  norm_num

end MathLab.LogCode.Residue

