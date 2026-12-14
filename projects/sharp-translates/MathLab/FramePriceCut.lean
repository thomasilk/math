import MathLab.FrameBudgetCells

/-! The continuous estimate starts exactly at scaled budget two, once
one copy fits. The first three terms of the exponential series locate the cutoff. -/
noncomputable section
namespace MathLab.Fill
open Real

theorem quadratic_exp {x : ℝ} (hx : 0 ≤ x) : 1+x+x^2/2 ≤ exp x := by
  have hh := sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  exact hh

theorem late_cell {h : ℝ} (hh : 0 < h) (hh' : h < 2) :
    ∃ t : ℕ, h < (t:ℝ)+1 ∧ exp (-h) < (1-h/(t+1))^t := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 1 (h*(h-1)/(2-h)))
  obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
  have ht₀ : (0:ℝ) < t := by linarith
  have h₀ : h < (t:ℝ)+1 := by linarith
  have h₁ := (div_lt_iff₀ (sub_pos.mpr hh')).mp ht₂
  have h₂ : (1:ℝ) < (1-h/(t+1))*(1+h/t+(h/t)^2/2) := by
    field_simp
    linarith only [mul_lt_mul_of_pos_left h₁ hh]
  have h₃ := sub_pos.mpr ((div_lt_one (by positivity : 0 < (t:ℝ)+1)).mpr h₀)
  have he : exp (-(h/t)) < 1-h/(t+1) := by
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    exact h₂.trans_le (mul_le_mul_of_nonneg_left (quadratic_exp (div_nonneg hh.le ht₀.le)) h₃.le)
  refine ⟨t,h₀,?_⟩
  have hp := pow_lt_pow_left₀ he (exp_pos _).le (show t ≠ 0 by exact_mod_cast ht₀.ne')
  rw [← exp_nat_mul,mul_neg,mul_div_cancel₀ _ ht₀.ne'] at hp
  exact hp

theorem threshold_fails {a c r L : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hL : 0 < L) (h : L*a < 1 ∨ L*c/r < 2) :
    ¬payable a c r L (r*(1-exp (-(L*c/r)))) := by
  have hp := div_pos (mul_pos hL hc) hr
  unfold payable
  split
  next _ =>
    have hh := exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
    exact not_le.mpr (mul_pos hr (sub_pos.mpr hh))
  next h₁ =>
    obtain ⟨t,ht,he⟩ := late_cell hp (h.resolve_left h₁)
    exact fun hall => (not_le.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left he 1) hr)) (hall t ht)

end MathLab.Fill
