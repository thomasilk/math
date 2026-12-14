module

public import MathLab.CodePaths

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function Complex ElPaths
variable {t : ℝ} {d : ℕ}

/-- A d-step preimage of the integer two for the greedy map. -/
def beforeTwo : ℕ → ℝ
  | 0 => 2
  | n+1 => letter 0 (beforeTwo n)

theorem before_bounds (d : ℕ) : seed ≤ beforeTwo d ∧ beforeTwo d ≤ 2 := by
  induction d with
  | zero => exact ⟨by rw [beforeTwo]; linarith [seed_bounds.2],le_rfl⟩
  | succ n ih =>
    rw [beforeTwo]
    refine ⟨first _ ih.1,?_⟩
    have hh := seed_spec.1.trans_le ih.1
    rw [letter,max_eq_left hh.le,Nat.cast_zero,zero_add,Real.log_le_iff_le_exp (by positivity)]
    linarith [seven_lt_exp,ih.2]

theorem before_exp (d : ℕ) : Real.exp (beforeTwo (d+1)) = beforeTwo d + 2 := by
  have hh := seed_spec.1.trans_le (before_bounds d).1
  rw [beforeTwo,letter,max_eq_left hh.le,Nat.cast_zero,zero_add,Real.exp_log (by positivity)]

theorem before_rest (d : ℕ) : rest (beforeTwo (d+1)) = beforeTwo d := by
  have hh := before_bounds d
  have hl : beforeTwo d - seed < 1 := by linarith [seed_bounds.1,hh.2]
  have hu : 0 ≤ beforeTwo d - seed := sub_nonneg.mpr hh.1
  have hz : take (beforeTwo (d+1)) = 0 := by
    rw [take,before_exp,add_sub_cancel_right]
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((Nat.floor_lt_one hu).mpr hl))
  rw [rest,before_exp,hz,Nat.cast_zero,sub_zero,add_sub_cancel_right]

theorem reaches_two (d : ℕ) : orbit (beforeTwo d) d = 2 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [orbit,iterate_succ_apply,before_rest]
    exact ih

theorem before_mem (d : ℕ) : (beforeTwo d : ℂ) ∈ rounds d := by
  induction d with
  | zero =>
    rw [beforeTwo,ofReal_ofNat]
    exact ofNat_mem (rounds 0) 2
  | succ n ih =>
    apply inside_stage
    apply log_both
    rw [← ofReal_exp,before_exp,ofReal_add,ofReal_ofNat]
    exact (rounds n).add_mem ih (ofNat_mem (rounds n) 2)

/-- The upper bound 2d+1 cannot be replaced by 2d, even using just
the greedy map on the interval from the seed to two. -/
theorem sharp (d : ℕ) :
    (beforeTwo d : ℂ) ∈ rounds d ∧ (orbit (beforeTwo d) (2*d) : ℂ) ∈ rounds d := by
  refine ⟨before_mem d,?_⟩
  have h := (fits_greedy (before_bounds d).1).edges
  have hw : Walk (embed (orbit (beforeTwo d))) d (2*d) := fun i _ _ => h i
  have h0 : embed (orbit (beforeTwo d)) d ∈ rounds 0 := by
    rw [embed,reaches_two,ofReal_ofNat]
    exact ofNat_mem (rounds 0) 2
  have hh := hw.travel h0 (by omega : d ≤ 2*d) (le_refl _)
  rw [show 0+(2*d-d)=d by omega] at hh
  exact hh

end MathLab.LogCode

