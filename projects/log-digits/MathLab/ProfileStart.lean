module

public import MathLab.ProfileNewPower
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- The fixed irrational algebraic multiplier lies strictly between 1 and 9/8. -/
def coeff : ℝ := (3+Real.sqrt 2)/4

theorem coeff_range : 1 < coeff ∧ coeff < 9/8 := by
  have h : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  unfold coeff
  constructor <;> linarith [Real.sqrt_two_lt_three_halves]

theorem coeff_out (q : ℚ) : (coeff:ℂ) ≠ (q:ℂ) := by
  rw [← Complex.ofReal_ratCast,Ne,Complex.ofReal_inj]
  intro h
  apply irrational_sqrt_two
  refine ⟨4*q-3,?_⟩
  unfold coeff at h
  push_cast
  linarith

theorem coeff_in : (coeff:ℂ) ∈ Numbers := by
  have hs : (Real.sqrt 2:ℂ) ∈ Numbers := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    rw [← ofReal_pow,Real.sq_sqrt (by norm_num),ofReal_ofNat]
    exact mem_algebraicClosure_iff.mp (show (2:ℂ) ∈ Numbers from ofNat_mem _ _)
  unfold coeff
  push_cast
  exact Numbers.div_mem (add_mem (ofNat_mem _ _) hs) (ofNat_mem _ _)

def anchor : ℕ → ℝ
  | 0 => 4/3
  | j+1 => back (anchor j)

theorem anchor_range (j : ℕ) : seed ≤ anchor j ∧ anchor j ≤ 4/3 := by
  induction j with
  | zero => exact ⟨seed_bounds.2.le,le_rfl⟩
  | succ j h =>
    have he := back_range h.1
    exact ⟨he.1,he.2.trans h.2⟩

theorem back_at (hd : Discrepancy) (h : seed ≤ t) (hu : t ≤ 2) (ha : At (t:ℂ) (2*i)) :
    At (back t:ℂ) (2*(i+1)) := by
  have e := greedy_edge (back_range h).1
  rw [back_rest h hu] at e
  exact downwards hd e ha

theorem anchor_level (hd : Discrepancy) (j : ℕ) : At (anchor j:ℂ) (2*j) := by
  induction j with
  | zero =>
    apply start
    rw [anchor]
    push_cast
    exact Numbers.div_mem (ofNat_mem _ _) (ofNat_mem _ _)
  | succ j ih =>
    obtain ⟨h,h'⟩ := anchor_range j
    exact back_at hd h (by linarith) ih

theorem anchor_output (j : ℕ) : j = 0 ∨ exp (anchor j:ℂ) ∈ rounds (j-1) := by
  cases j with
  | zero => exact .inl rfl
  | succ j =>
    right
    rw [anchor,← ofReal_exp,back_exp (anchor_range _).1,ofReal_add,ofReal_ofNat]
    have hp (i : ℕ) : (anchor i:ℂ) ∈ rounds i := by
      induction i with
      | zero =>
        rw [anchor]
        push_cast
        exact Numbers.div_mem (ofNat_mem _ _) (ofNat_mem _ _)
      | succ i hi =>
        apply inside_stage
        apply log_both
        rw [anchor,← ofReal_exp,back_exp (anchor_range _).1,ofReal_add,ofReal_ofNat]
        exact add_mem hi (ofNat_mem _ _)
    exact add_mem (hp j) (ofNat_mem _ _)

end MathLab.ElPaths.Levels

