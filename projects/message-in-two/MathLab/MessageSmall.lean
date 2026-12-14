module

public import MathLab.MessageSquaring

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- The tangent bound at 0, rounded down. -/
theorem initLo (S K d : ℕ) (hk : 0 < K) :
    ((S*(K+d)/K:ℕ):ℝ) ≤ (S:ℝ)*Real.exp ((d:ℝ)/K) := by
  have kp : 0 < (K:ℝ) := by positivity
  have h0 := Real.add_one_le_exp ((d:ℝ)/K)
  apply le_of_mul_le_mul_right _ kp
  apply (div_low _ _).trans
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0
    (Nat.cast_nonneg (α := ℝ) S)) kp.le)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ kp.ne']
  linarith

/-- Apply the same tangent estimate at the negative input. -/
theorem initHi (S K d : ℕ) (hd : d < K) :
    (S:ℝ)*Real.exp ((d:ℝ)/K) ≤ ((S*K/(K-d)+1:ℕ):ℝ) := by
  have kp : 0 < (K:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hd
  have kd : 0 < ((K-d:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  have h0 := Real.add_one_le_exp (-((d:ℝ)/K))
  have h1 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos ((d:ℝ)/K)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 kp.le
  rw [mul_right_comm,add_mul,neg_mul,div_mul_cancel₀ _ kp.ne'] at h2
  apply le_of_mul_le_mul_right _ kd
  apply le_trans _ (div_high (S*K) (K-d) (Nat.sub_pos_of_lt hd))
  rw [Nat.cast_sub hd.le,Nat.cast_mul,mul_assoc,mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa [sub_eq_add_neg,add_comm] using h2

/-- Squaring n times undoes division of the input by 2^n. -/
theorem undo (d P n : ℕ) :
    (2:ℝ)^n * ((d:ℝ)/((P*2^n:ℕ):ℝ)) = (d:ℝ)/P := by
  push_cast
  rw [← div_div, mul_div_cancel₀ _ (by positivity)]

end MathLab.LogCode.Residue

