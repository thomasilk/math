import MathLab.GridMass

/-!
Between two consecutive support points, the weighted sum is affine in
the reciprocal of its argument. Its exact slope forces zero residuals
at the endpoints.
-/
noncomputable section
namespace MathLab.Grid.Example
open Real Finset

theorem ramp_formula {n : ℕ} (hn : 0 < n) {z : ℝ} (hl : (n : ℝ) ^ 4 ≤ z)
    (hr : z ≤ ((n : ℝ) + 1) ^ 4) :
    ramp z = ∑ m ∈ Icc 1 (n ^ 4), mass m / m - slope n * (1 / z) := by
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hl
  have hm : n ^ 4 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa only [Nat.cast_pow] using hl)
  unfold ramp
  rw [← sum_subset (Icc_subset_Icc_right (a := 1) hm)]
  · rw [← mass_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun m h => ?_
    have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp h).1
    have hmz : (m : ℝ) ≤ z := (Nat.le_floor_iff hz.le).mp ((mem_Icc.mp h).2.trans hm)
    rw [posPart_def, sup_eq_left.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le hp hmz)),
      mul_sub, mul_one_div]
  · intro m h h'
    by_cases h0 : mass m = 0
    · rw [h0, zero_mul]
    obtain ⟨k, rfl⟩ := support h0
    have hk : n < k := lt_of_not_ge fun hk =>
      h' (mem_Icc.mpr ⟨(mem_Icc.mp h).1, fourth_strict.monotone hk⟩)
    have hzk : z ≤ ((k ^ 4 : ℕ) : ℝ) := by
      refine hr.trans ?_
      rw [Nat.cast_pow, ← Nat.cast_add_one]
      exact_mod_cast fourth_strict.monotone hk
    rw [posPart_def, sup_eq_right.mpr (sub_nonpos.mpr (one_div_le_one_div_of_le hz hzk)),
      mul_zero]

theorem ramp_diff {n : ℕ} (hn : 0 < n) {z : ℝ} (hl : (n : ℝ) ^ 4 ≤ z)
    (hr : z ≤ ((n : ℝ) + 1) ^ 4) :
    ramp z - ramp ((n : ℝ) ^ 4) = slope n * (1 / (n : ℝ) ^ 4 - 1 / z) := by
  rw [ramp_formula hn hl hr, ramp_formula hn le_rfl (hl.trans hr)]
  ring

theorem at_sample {n : ℕ} (hn : 0 < n) : ramp ((n : ℝ) ^ 4) = log ((n : ℝ) ^ 4) := by
  induction n, hn using Nat.le_induction with
  | base => simp [ramp]
  | succ n hn ih =>
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt : (n : ℝ) ^ 4 < ((n : ℝ) + 1) ^ 4 := by gcongr; linarith
    have hs := ramp_diff hn hlt.le le_rfl
    have hd := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hlt)
    rw [slope, ite_eq_right (Nat.ne_of_gt hn), secant, div_mul_cancel₀ _ hd.ne', ih] at hs
    rw [Nat.cast_add_one]
    linarith only [hs]

theorem sample_zero (n : ℕ) (hn : 1 ≤ n) : residual ((n : ℝ) ^ 4) = 0 :=
  sub_eq_zero.mpr (at_sample hn)

theorem inside {n : ℕ} (hn : 0 < n) {z : ℝ} (hl : (n : ℝ) ^ 4 ≤ z)
    (hr : z ≤ ((n : ℝ) + 1) ^ 4) :
    residual z = slope n * (1 / (n : ℝ) ^ 4 - 1 / z) +
      (log ((n : ℝ) ^ 4) - log z) := by
  rw [← ramp_diff hn hl hr, at_sample hn, residual]
  ring

end MathLab.Grid.Example
