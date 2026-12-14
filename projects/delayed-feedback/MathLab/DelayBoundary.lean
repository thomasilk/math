import MathLab.DelayExact

/-! At the critical exponent, compare each term to the factorial sequence at the preceding multiple of p. Equality holds along multiples. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {k p : ℕ}

theorem floor_norm (hk : 0 < k) (p n : ℕ) :
    ‖(shift (k*p) p ^ k)^n‖ = (((n/p).factorial:ℝ)⁻¹)^p := by
  rw [← pow_mul, power_norm, heights, Nat.mul_div_mul_left _ _ hk, inv_pow]

theorem floor_lower (hk : 0 < k) (hp : 0 < p) {n : ℕ} (hn : 0 < n/p) :
    p * rate (device 0 ^ (0+1)) (n/p) ≤ rate (shift (k*p) p ^ k) n := by
  rw [rate, rate, block_norm, floor_norm hk, ← Real.rpow_natCast_mul (by positivity), ← mul_assoc]
  have hc : (p:ℝ)*(↑(n/p:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n p
  apply mul_le_mul hc _ (by positivity) (by positivity)
  have he : (1:ℝ) ≤ (n/p).factorial := by exact_mod_cast Nat.factorial_pos _
  apply Real.rpow_le_rpow_of_exponent_ge (by positivity) (inv_le_one_of_one_le₀ he)
  have ht : 0 < (↑(n/p:ℕ):ℝ) := by exact_mod_cast hn
  have ha : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hc
  rw [← mul_div_assoc, mul_one]
  exact (div_le_div_iff₀ ha ht).mpr (by simpa)

theorem boundary_rate (hk : 0 < k) (hp : 0 < p) :
    lowerRate (shift (k*p) p ^ k) = ENNReal.ofReal (p * Real.exp 1) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  apply le_antisymm
  · apply liminf_le_of_frequently_le'
    apply frequently_atTop.2
    intro N
    let s := N+1
    have hs : 0 < s := Nat.succ_pos _
    refine ⟨p*s, (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hp), ENNReal.ofReal_le_ofReal ?_⟩
    rw [rate, floor_norm hk, Nat.mul_div_cancel_left _ hp, ← Real.rpow_natCast_mul (by positivity),
      Nat.cast_mul, show (p:ℝ)*(1/(↑p*↑s)) = 1/(s:ℝ) by field_simp, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp'.le
    apply le_of_pow_le_pow_left₀ hs.ne' (Real.exp_pos _).le
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) hs.ne', ← div_eq_mul_inv,
      ← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
  · by_contra! h
    obtain ⟨r,hr,h1,h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have ht : ENNReal.ofReal (r/p) < lowerRate (device 0 ^ (0+1)) := by
      rw [rate_equality, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), div_lt_iff₀ hp', mul_comm]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h2
    have he := eventually_lt_of_lt_liminf ht
    have hd := Nat.tendsto_div_const_atTop hp.ne'
    apply h1.not_ge
    refine le_liminf_of_le (h:=?_)
    filter_upwards [hd.eventually he, hd.eventually (eventually_gt_atTop 0)] with n hn hq
    have hu : r/p < rate (device 0 ^ (0+1)) (n/p) := by
      by_contra! he'
      exact hn.not_ge (ENNReal.ofReal_le_ofReal he')
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (by rw [mul_comm]; exact ((div_lt_iff₀ hp').mp hu).le) (floor_lower hk hp hq)

end MathLab.Delay
