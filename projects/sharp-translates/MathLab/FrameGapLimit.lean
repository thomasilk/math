import MathLab.FrameExactLoss

/-! Optimal loss along any growing budget and at the two logarithmic
budgets of interest. -/
noncomputable section
namespace MathLab.Fill
open Real

open Filter Topology

theorem limit_general {L : ℝ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun b => b^4*(gap b (L b)-exp (-(L b)))) atTop (𝓝 19) := by
  have hc : Tendsto (fun b : ℝ => (b^4)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).inv_tendsto_atTop
  have hu : Tendsto (fun b => 19-196*(b^4)⁻¹-84/(L b)) atTop (𝓝 19) := by
    have hh := (tendsto_const_nhds (x := (19:ℝ))).sub (hc.const_mul 196)
    simpa using hh.sub ((tendsto_const_nhds (x := (84:ℝ))).div_atTop hL)
  have he := (eventually_ge_atTop (2:ℝ)).and (hL.eventually (eventually_gt_atTop 0))
  exact hu.squeeze' tendsto_const_nhds
    (he.mono fun _ h => (gap_sides h.1 h.2).1)
    (he.mono fun _ h => (gap_sides h.1 h.2).2)

theorem log_growth : Tendsto (fun b : ℝ => log (1+2*b^2)) atTop atTop :=
  tendsto_log_atTop.comp ((tendsto_const_nhds (x := (1:ℝ))).add_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num : (0:ℝ) < 2)))

theorem limit_single :
    Tendsto (fun b => b^4*(gap b (log (1+2*b^2))-1/(2*b^2))) atTop (𝓝 (75/4)) := by
  have hc : Tendsto (fun b : ℝ => (b^2)⁻¹+2) atTop (𝓝 2) := by
    simpa using ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).inv_tendsto_atTop.add_const 2)
  have h := (limit_general log_growth).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div (hc.const_mul 2) (by norm_num))
  rw [show (19:ℝ)-1/(2*2) = 75/4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  rw [exp_neg, exp_log (by positivity)]
  have he : (b^2)⁻¹+2 = (1+2*b^2)/b^2 := by field_simp
  simp only [Pi.div_apply,he]
  field_simp
  ring

theorem limit_double :
    Tendsto (fun b => b^4*gap b (2*log (1+2*b^2))) atTop (𝓝 (77/4)) := by
  have hc : Tendsto (fun b : ℝ => (b^2)⁻¹+2) atTop (𝓝 2) := by
    simpa using ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).inv_tendsto_atTop.add_const 2)
  have h := (limit_general (log_growth.const_mul_atTop (by norm_num : (0:ℝ) < 2))).add
    ((tendsto_const_nhds (x := (1:ℝ))).div (hc.pow 2) (by norm_num))
  rw [show (19:ℝ)+1/2^2 = 77/4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  rw [exp_neg, show exp (2*log (1+2*b^2)) = (1+2*b^2)^2 by
    rw [two_mul,exp_add,exp_log (by positivity),sq (1+2*b^2)]]
  have he : (b^2)⁻¹+2 = (1+2*b^2)/b^2 := by field_simp
  simp only [Pi.div_apply,he]
  field_simp
  ring

end MathLab.Fill
