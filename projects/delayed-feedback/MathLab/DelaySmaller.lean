import MathLab.DelayPower

/-! Above the critical exponent, use only multiples of the block length. Bound the reciprocal factorial by one term of the exponential series. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem factorial_small {m p k : ℕ} (hk : m < k*p) {ε : ℝ} (hε : 0 < ε)
    {s : ℕ} (hs : 0 < s) (hb : (m:ℝ)^m * Real.exp 1 ^ p / ε^m ≤ (s:ℝ)) :
    ((↑(m*s):ℝ)^(m*s)) * (((k*s).factorial : ℝ)^p)⁻¹ ≤ ε^(m*s) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s:ℝ) := by positivity
  have ha : ((s:ℝ)^(k*s))/((k*s).factorial : ℝ) ≤ Real.exp 1 ^s := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ hs0.le _
  have hx : (m:ℝ)^m * Real.exp 1 ^ p ≤ (s:ℝ) * ε^m :=
    (div_le_iff₀ (by positivity)).mp hb
  have hy : ((m:ℝ)*s)^m * (Real.exp 1)^p ≤ (s:ℝ)^(k*p)*ε^m := by
    rw [mul_pow, mul_right_comm]
    calc
      _ ≤ ((s:ℝ)*ε^m)*s^m := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (s:ℝ)^(m+1)*ε^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs' hk) (by positivity)
  have he := pow_le_pow_left₀ (by positivity) hy s
  rw [mul_pow, mul_pow ((s:ℝ)^(k*p)), ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_right_comm k p s, mul_comm p s, pow_mul (Real.exp 1) s p, pow_mul (s:ℝ) (k*s) p] at he
  rw [Nat.cast_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hu := pow_le_pow_left₀ (by positivity) ha p
  rw [div_pow, div_le_iff₀ (by positivity)] at hu
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((s:ℝ)^(k*s))^p by positivity)
  calc
    _ ≤ ((m:ℝ)*s)^(m*s) * ((Real.exp 1^s)^p * ((k*s).factorial : ℝ)^p) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (((m:ℝ)*s)^(m*s) * (Real.exp 1^s)^p) * ((k*s).factorial : ℝ)^p := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right he
        (show 0 ≤ ((k*s).factorial:ℝ)^p by positivity) using 1
      ring

theorem small_rate {m p k : ℕ} (hm : 0 < m) (hk : m < k*p) :
    lowerRate ((shift m p)^k) = 0 := by
  by_contra ht
  obtain ⟨ε,_,hε,hl⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr ht)
  have he := ENNReal.ofReal_pos.mp hε
  apply hl.not_ge
  apply liminf_le_of_frequently_le'
  apply frequently_atTop.2
  intro N
  obtain ⟨s,⟨hs,hn⟩,hb⟩ := (((eventually_gt_atTop 0).and (eventually_ge_atTop N)).and
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((m:ℝ)^m * Real.exp 1 ^ p / ε^m)))).exists
  refine ⟨m*s, hn.trans (Nat.le_mul_of_pos_left s hm), ENNReal.ofReal_le_ofReal ?_⟩
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos hm hs).ne' he.le
  rw [← power_rate _ (Nat.mul_pos hm hs), ← pow_mul, power_norm, heights,
    mul_left_comm k m s, Nat.mul_div_cancel_left _ hm]
  exact factorial_small hk he hs hb

end MathLab.Delay
