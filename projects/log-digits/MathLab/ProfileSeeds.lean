module

public import MathLab.ProfileStart

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- One algebraic rescaling of each member of the inverse chain. -/
def U (j : ℕ) : ℝ := anchor j * coeff

theorem U_range (j : ℕ) : seed ≤ U j ∧ U j ≤ 3/2 := by
  obtain ⟨h,hu⟩ := anchor_range j
  have ht : 0 < anchor j := seed_spec.1.trans_le h
  unfold U
  constructor
  · exact h.trans (le_mul_of_one_le_right ht.le coeff_range.1.le)
  · calc
      _ ≤ (4/3:ℝ)*(9/8) := mul_le_mul hu coeff_range.2.le
        (by linarith [coeff_range.1]) (by norm_num)
      _ = 3/2 := by norm_num

theorem U_pos (j : ℕ) : 1 < U j := seed_bounds.1.trans_le (U_range j).1

theorem U_at (hd : Discrepancy) (j : ℕ) : At (U j:ℂ) (2*j) := by
  rw [U,ofReal_mul]
  exact (anchor_level hd j).mul_low (nums coeff_in _)
    (ofReal_ne_zero.mpr (by linarith [coeff_range.1]))

theorem U_exp (hd : Discrepancy) (j : ℕ) : At (exp (U j:ℂ)) (2*j+1) := by
  have hn : (U j:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [U_pos j])
  rw [U,ofReal_mul] at hn ⊢
  rw [← sub_zero ((anchor j:ℂ)*coeff)]
  exact new_power hd (anchor_level hd j) (anchor_output j)
    coeff_in coeff_out (zero_mem _) (by rwa [sub_zero])

theorem U_sub_exp (hd : Discrepancy) (j : ℕ) : At (exp ((U j:ℂ)-1)) (2*j+1) := by
  have hn : (U j:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (U_pos j).ne')
  rw [U,ofReal_mul] at hn ⊢
  exact new_power hd (anchor_level hd j) (anchor_output j)
    coeff_in coeff_out (one_mem _) hn

def Pair (i j : ℕ) (t : ℝ) : Prop :=
  seed ≤ t ∧ t ≤ 2 ∧ At (t:ℂ) (2*i) ∧ At (exp (t:ℂ)) (2*j+1)

theorem same (hd : Discrepancy) (j : ℕ) : Pair j j (U j) :=
  ⟨(U_range j).1,by linarith [(U_range j).2],U_at hd j,U_exp hd j⟩

theorem odd_start (hd : Discrepancy) (j : ℕ) :
    ∃ t : ℝ, seed ≤ t ∧ t ≤ 2 ∧ At (t:ℂ) (2*j+1) := by
  refine ⟨Real.exp (U j) * (1/8) + 1,?_,?_,?_⟩
  · linarith [Real.exp_le_exp.mpr (U_range j).1,seed_spec.2,seed_bounds.2]
  · have he : Real.exp 2 < 8 := by
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_lt_d9,Real.exp_one_gt_d9]
    linarith [Real.exp_le_exp.mpr (show U j ≤ 2 by linarith [(U_range j).2])]
  · push_cast
    exact ((U_exp hd j).scale ((rounds j).div_mem (one_mem _) (ofNat_mem _ _))
      (by norm_num)).add_low (one_mem _)

end MathLab.ElPaths.Levels

