import MathLab.FrequencyDistance

/-!
A quantitative estimate for suppressing every wave outside a chosen gap.
The constant depends on the gap and the approximation threshold.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {d m r : ℕ} {a : Fin d → ℝ} {κ L δ u σ : ℝ}

def cost (a : Fin d → ℝ) (L κ δ : ℝ) := (1 + ‖a‖ + δ⁻¹) * L ^ κ

theorem cost_pos (a : Fin d → ℝ) (hL : 1 ≤ L) (κ : ℝ) (hδ : 0 < δ) :
    0 < cost a L κ δ := by
  unfold cost
  positivity

theorem basic_bound (hl : Lower a L κ) (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hm : 0 < m)
    (hδ : 0 < δ) (hu : δ ≤ |u|) :
    (m : ℝ) * ‖response m u (steps a)‖ ≤ cost a L κ δ * (1 + |u|) ^ κ := by
  let H := L * (1 + |u|)
  have hh : L ≤ H := le_mul_of_one_le_right (by linarith) (by simp)
  have hp : 0 < H := by linarith
  let B := 2 * (m : ℝ) * ‖response m u (steps a)‖
  have hb : 0 ≤ B := by unfold B; positivity
  have hmb : (m : ℝ) * ‖response m u (steps a)‖ ≤ B := by
    unfold B
    linarith only [show 0 ≤ (m : ℝ) * ‖response m u (steps a)‖ by positivity]
  refine hmb.trans ?_
  unfold cost
  rw [mul_assoc, ← Real.mul_rpow (by linarith : 0 ≤ L) (by positivity)]
  change B ≤ _ * H ^ κ
  by_cases hq : round u = 0
  · have h₀ : B * |u| ≤ 1 := by
      simpa only [mul_one, hq, Int.cast_zero, sub_zero] using response_dist hm u
        (show (1 : ℝ) ∈ steps a from List.mem_cons_self)
    have h₁ : B ≤ δ⁻¹ := by
      rw [← one_div, le_div_iff₀ hδ]
      exact (mul_le_mul_of_nonneg_left hu hb).trans h₀
    exact h₁.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ 1 + ‖a‖)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hL.trans hh) hκ)))
  · have hq' := hl.both (show 1 ≤ 1 + |u| by simp) (round u) hq (round_bound u)
      (fun i => round (u * a i))
    have hpair := (mul_le_mul_of_nonneg_left hq' hb).trans (rounded_pair hm u a)
    change B * H ^ (-κ) ≤ _ at hpair
    rw [rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hpair
    exact hpair.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))

theorem power_bound (hl : Lower a L κ) (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hm : 0 < m)
    (hδ : 0 < δ) (hu : δ ≤ |u|) (hσ : 0 ≤ σ) (hr : σ ≤ (r : ℝ)) :
    (m : ℝ) ^ σ * ‖response m u (repeated r (steps a))‖ ≤
      cost a L κ δ ^ σ * (1 + |u|) ^ (κ * σ) := by
  rw [response_repeated, norm_pow, ← Real.rpow_natCast]
  have h := Real.rpow_le_rpow (by positivity) (basic_bound hl hL hκ hm hδ hu) hσ
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (cost_pos a hL κ hδ).le (by positivity), ← Real.rpow_mul (by positivity)] at h
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge'
    (norm_nonneg _) (response_le hm _ _) hσ hr) (by positivity)).trans h

end MathLab.Frequencies
