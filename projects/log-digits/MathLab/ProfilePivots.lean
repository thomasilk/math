module

public import MathLab.ProfileSeeds

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- A drop of one half-step. -/
def oneLess (j : ℕ) := U j - 1 + anchor (j+1)

theorem one_less (hd : Discrepancy) (j : ℕ) : Pair (j+1) j (oneLess j) := by
  have hf := anchor_range (j+1)
  have hu := U_range j
  unfold Pair oneLess
  refine ⟨by linarith [U_pos j],by linarith,?_,?_⟩
  · push_cast
    rw [add_comm]
    apply (anchor_level hd (j+1)).add_low
    rw [show 2*(j+1)-1=2*j+1 by omega,odd_stair]
    exact sub_mem (lower _ (U_at hd j).even) (one_mem _)
  · push_cast
    rw [exp_add,anchor,← ofReal_exp (back _),back_exp (anchor_range j).1,
      ofReal_add,ofReal_ofNat]
    have hp : (anchor j:ℂ) + 2 ≠ 0 := by
      rw [← ofReal_ofNat 2,← ofReal_add]
      exact ofReal_ne_zero.mpr (by linarith [(anchor_range j).1,seed_bounds.1])
    exact (U_sub_exp hd j).scale (add_mem (anchor_level hd j).even (ofNat_mem _ _)) hp

/-- A drop of three half-steps. -/
def threeLess (j : ℕ) := Real.log (Real.exp (U j)+1)

theorem three_range (j : ℕ) : seed ≤ threeLess j ∧ threeLess j ≤ 2 := by
  have h : 0 < Real.exp (U j)+1 := by positivity
  unfold threeLess
  constructor
  · rw [← Real.exp_le_exp,Real.exp_log h]
    linarith [Real.exp_le_exp.mpr (U_range j).1]
  · rw [← Real.exp_le_exp,Real.exp_log h]
    have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/2))
      (Real.exp_pos (3/2)).le
    rw [← Real.exp_add,show (1:ℝ)/2+3/2=2 by norm_num] at hl
    linarith [Real.add_one_le_exp (3/2),Real.exp_le_exp.mpr (U_range j).2]

theorem three_less (hd : Discrepancy) (j : ℕ) : Pair (j+2) j (threeLess j) := by
  have e : exp (threeLess j:ℂ) = exp (U j:ℂ)+1 := by
    rw [← ofReal_exp,threeLess,Real.exp_log (by positivity),ofReal_add,ofReal_exp,ofReal_one]
  have hn : (threeLess j:ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (seed_spec.1.trans_le (three_range j).1).ne'
  exact ⟨(three_range j).1,(three_range j).2,
    jump_three hd (U_at hd j).even (U_exp hd j) hn e,
    e.symm ▸ (U_exp hd j).add_low (one_mem _)⟩

theorem pivot (hd : Discrepancy) (hj : j ≤ i) (hi : i ≤ j+2) :
    ∃ t, Pair i j t := by
  rcases (show i=j ∨ i=j+1 ∨ i=j+2 by omega) with rfl|rfl|rfl
  · exact ⟨_,same hd _⟩
  · exact ⟨_,one_less hd _⟩
  · exact ⟨_,three_less hd _⟩

end MathLab.ElPaths.Levels

