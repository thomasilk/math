import MathLab.FrameSlack
import MathLab.FrameGroupProportion

/-! At every fixed feasible aspect ratio away from the endpoint, the
finite-sample guarantee cannot be increased by any positive amount. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c m r w : ℝ} {p : ℚ} {t : ℕ}

theorem hard_interior (H : AdmissibleRate a c m r)
    (he : r*(1-r)*(m-a^2) = (c-r*a)^2)
    (ha : a ≤ 1) (hp : 0 < (p:ℝ)) (hpa : a*p < 1)
    (hw : guaranteed r c 1 p t < w) :
    hard a c m p t w := by
  let z := max r (c*(p:ℝ))
  have ha' := H.positive.trans_le H.le
  have hz : 0 < z := H.fraction.trans_le (le_max_left ..)
  have hz' : z*a < c := by
    unfold z
    rw [max_mul_of_nonneg _ _ ha'.le,max_lt_iff]
    exact ⟨H.slope,by linarith only [mul_lt_mul_of_pos_left hpa H.positive]⟩
  have hw' : z*(1-(1-c*p/z)^t) < w := by
    simpa only [guaranteed,mul_one,z] using hw
  have h₀ : ContinuousAt (fun s : ℝ => s*a) z := by fun_prop
  have h₁ : ContinuousAt (fun s : ℝ => s*(1-(1-c*p/s)^t)) z := by fun_prop (disch := positivity)
  obtain ⟨s,hs,hs₁,hs₂⟩ := upper_rat ((h₀.eventually_lt continuousAt_const hz').and
    (h₁.eventually_lt continuousAt_const hw'))
  change (s:ℝ)*a < c at hs₁
  have hs₀ := hz.trans hs
  have hs' : (s:ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ ha'.le
    simpa using hs₁.trans_le H.le
  have hc : c*p < (s:ℝ) := (le_max_right ..).trans_lt hs
  have hr : r < (s:ℝ) := (le_max_left ..).trans_lt hs
  have hslack := right_slack H.positive H.le H.fraction H.proper he hr hs₁
  have h₃ := sub_pos.mpr hs'
  have h₄ := mul_nonneg (sub_nonneg.mpr H.le) hp.le
  have h₅ : (a-c)*p ≤ 1-(s:ℝ) := by
    have hl := mul_le_mul_of_nonneg_left hpa.le (sub_nonneg.mpr H.le)
    apply le_of_mul_le_mul_right _ ha'
    linarith only [hs₁,hl]
  exact round_visible hp hs₀ hs' (div_nonneg (mul_pos H.positive hp).le hs₀.le)
    ((div_lt_one hs₀).mpr hc) (div_nonneg h₄ h₃.le) ((div_le_one h₃).mpr h₅) ha
    (mul_div_cancel₀ _ hs₀.ne') (mul_div_cancel₀ _ h₃.ne')
    (fit_energy hs₀ hs' hp hslack) hs₂

end Stars.Two

end MathLab.Fill
