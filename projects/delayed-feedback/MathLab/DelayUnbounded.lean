import MathLab.DelayPower

/-! Below the critical exponent, the lower limit is infinite. An elementary upper bound on the factorial is enough. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem factorial_bound {m p k : ℕ} (hp : 0 < p) (hk : k*p < m) {q : ℕ} (hq : 0 < q) :
    heights m p (k*q)^m ≤ ((q:ℝ)^q)^(k*p) := by
  have hm : 0 < m := by omega
  have ha : k*q/m ≤ q := by
    have hu : k ≤ m := (Nat.le_mul_of_pos_right k hp).trans hk.le
    exact (Nat.div_le_div_right (Nat.mul_le_mul_right q hu)).trans (Nat.mul_div_cancel_left q hm).le
  have he : (k*q/m).factorial ≤ q^(k*q/m) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left ha _)
  have hc : ((k*q/m)*p)*m ≤ q*(k*p) := by
    rw [mul_right_comm, ← mul_assoc q, mul_comm q k]
    exact Nat.mul_le_mul_right p (Nat.div_mul_le_self _ _)
  unfold heights
  exact_mod_cast (Nat.pow_le_pow_left (Nat.pow_le_pow_left he p) m).trans
    (by rw [← pow_mul, ← pow_mul, ← pow_mul]; rw [← mul_assoc]; exact Nat.pow_le_pow_right hq hc :
      ((q^(k*q/m))^p)^m ≤ (q^q)^(k*p))

theorem unbounded_rate {m p k : ℕ} (hp : 0 < p) (hk : k*p < m) :
    lowerRate ((shift m p)^k) = ⊤ := by
  by_contra ht
  let r := (lowerRate ((shift m p)^k)).toReal + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  obtain ⟨q,⟨hq,hb⟩,hl⟩ := lowerRate.pick ht (show (lowerRate ((shift m p)^k)).toReal < r by
    unfold r; linarith) ((eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r^m))))
  have hb' : (r^m)^q < (q:ℝ)^q := pow_lt_pow_left₀ hb (by positivity) hq.ne'
  have hu := pow_lt_pow_left₀ hl (rate_nonneg _ _) hq.ne'
  rw [← power_rate _ hq, ← pow_mul, power_norm, ← div_eq_mul_inv] at hu
  have he := (div_lt_iff₀ (heights_pos _ _ _)).mp hu
  have hf := pow_lt_pow_left₀ he (by positivity) (show m ≠ 0 by omega)
  rw [mul_pow, ← pow_mul r, mul_comm q m, pow_mul r] at hf
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hh : 1 ≤ (q:ℝ)^q := one_le_pow₀ hq'
  apply hf.not_ge
  calc
    _ ≤ (q:ℝ)^q * ((q:ℝ)^q)^(k*p) :=
      mul_le_mul hb'.le (factorial_bound hp hk hq) (pow_nonneg (heights_pos _ _ _).le _) (by positivity)
    _ = ((q:ℝ)^q)^(k*p+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hh hk

end MathLab.Delay
