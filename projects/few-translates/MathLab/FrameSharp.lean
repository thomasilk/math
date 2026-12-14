import MathLab.FrameDensity

/-!
Sharpness of the arithmetic loss for the family of stars.
For every smaller coefficient, eventually every permitted sample
misses more than that coefficient divided by N, where N=b².
-/
noncomputable section
namespace MathLab.Fill
open Real Filter Topology

theorem active_limit : Tendsto active atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have he : Tendsto (fun x : ℝ => (8-x⁻¹)^2 / (8*(8+x⁻¹))) atTop
      (𝓝 ((8-(0:ℝ))^2 / (8*(8+0)))) :=
    ((hi.const_sub 8).pow 2).div ((hi.const_add 8).const_mul 8) (by norm_num)
  norm_num at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold active
  field_simp

theorem inactive_limit : Tendsto (fun x => x*(1-active x)) atTop (𝓝 (3/8)) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have he : Tendsto (fun x : ℝ => (24-x⁻¹) / (64+8*x⁻¹)) atTop
      (𝓝 ((24-(0:ℝ)) / (64+8*0))) :=
    (hi.const_sub 24).div ((hi.const_mul 8).const_add 64) (by norm_num)
  norm_num at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold active
  field_simp
  ring

theorem log_cost_limit : Tendsto (fun x : ℝ => log (1+2*x)/x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => 1+2*x) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (max 0 a)] with x hx
    have := le_trans (le_max_left _ _) hx
    have := le_trans (le_max_right _ _) hx
    linarith
  have he := ((tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht).const_mul 2
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_comm]
  ring

theorem survival_limit : Tendsto (fun x => x*starSurvival x) atTop (𝓝 (1/2)) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have he : Tendsto (fun x : ℝ => exp (-(8*(log (1+2*x)/x))) / (2+x⁻¹)) atTop
      (𝓝 (exp (-(8*(0:ℝ))) / (2+0))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp (log_cost_limit.const_mul 8).neg).div (hi.const_add 2) (by norm_num)
  norm_num at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold starSurvival
  field_simp
  ring

theorem star_limit : Tendsto (fun x => x*(1-active x + active x * starSurvival x))
    atTop (𝓝 (7/8)) := by
  have he := inactive_limit.add (active_limit.mul survival_limit)
  rw [show (3:ℝ)/8 + 1*(1/2) = 7/8 by norm_num] at he
  exact he.congr' (Eventually.of_forall (fun _ => by ring))

theorem star_sharp {c : ℝ} (hc : c < 7/8) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, t * active N / N ≤ log (1+2*(N:ℝ)) →
      c < N * (1-active N + active N * (((N^4-t).choose (N^3) : ℝ) / ((N^4).choose (N^3) : ℝ))) := by
  have hl := (star_limit.comp tendsto_natCast_atTop_atTop).eventually_const_lt hc
  filter_upwards [hl, eventually_ge_atTop 4] with N hn hN
  intro t ht
  have hh : 0 ≤ active N := by unfold active; positivity
  exact hn.trans_le (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (star_bound hN ht) hh) _) (Nat.cast_nonneg _))

end MathLab.Fill

