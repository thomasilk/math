import MathLab.DelayExample

/-! For a fixed loss of k factorial factors, the limiting coefficient is still at most e. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {A : Type*} [NormedRing A] {T : A}

theorem finite_prefix_rate (k : ℕ) (h : ∀ n : ℕ, ‖T^n‖ ≤ ((n-k).factorial:ℝ)⁻¹) :
    lowerRate T ≤ ENNReal.ofReal (Real.exp 1) := by
  have he := Real.exp_pos 1
  have hu (c : ℝ) (hc : Real.exp 1 < c) : lowerRate T ≤ ENNReal.ofReal c := by
    let r := c / Real.exp 1
    have hr : 1 < r := (one_lt_div he).mpr hc
    have hp : 0 < r := zero_lt_one.trans hr
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop k,
      (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually (gt_mem_nhds zero_lt_one)]
      with n hn hk ht
    have hlt : (n:ℝ)^k ≤ r^n := (div_lt_one (by positivity)).mp ht |>.le
    apply ENNReal.ofReal_le_ofReal
    apply le_of_pow_le_pow_left₀ hn.ne' (he.trans hc).le
    have hb : (n.descFactorial k:ℝ) ≤ r^n :=
      (show (n.descFactorial k:ℝ) ≤ (n:ℝ)^k by exact_mod_cast Nat.descFactorial_le_pow n k).trans hlt
    rw [← power_rate _ hn,show c = Real.exp 1 * r by unfold r;field_simp,mul_pow,← Real.exp_nat_mul,mul_one]
    calc
      _ ≤ (n:ℝ)^n * ((n-k).factorial:ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (h _) (by positivity)
      _ = ((n:ℝ)^n/n.factorial) * (n.descFactorial k:ℝ) := by
        have hn' : 0 < (n.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hk
        rw [← Nat.factorial_mul_descFactorial hk,Nat.cast_mul]
        field_simp
      _ ≤ _ := mul_le_mul (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) _) hb
        (by positivity) (Real.exp_pos _).le
  have hne : lowerRate T ≠ ⊤ := ((hu (Real.exp 1+1) (by linarith)).trans_lt
    ENNReal.ofReal_lt_top).ne
  rw [ENNReal.le_ofReal_iff_toReal_le hne he.le]
  apply le_of_forall_pos_le_add
  intro ε hε
  exact (ENNReal.le_ofReal_iff_toReal_le hne (by positivity)).mp (hu _ (by linarith))

end MathLab.Pole
