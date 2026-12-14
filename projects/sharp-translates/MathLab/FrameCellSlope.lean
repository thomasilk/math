import MathLab.FrameFinitePrice

/-! The successive comparisons of missed fractions can change sign only once. -/
noncomputable section
namespace MathLab.Fill
open Real

open Set

variable {h x y z u : ℝ}

def missSlope (h y : ℝ) : ℝ := log (1-h/y)+h*(y-1)/(y*(y-h))

theorem logMiss_deriv' (hh : 0 < h) (hy : h < y) :
    HasDerivAt (logMiss h) (missSlope h y) y := by
  have hp := hh.trans hy
  have hq := sub_pos.mpr ((div_lt_one hp).mpr hy)
  have he : missSlope h y = log (1-h/y)+(y-1)*(h/y^2/(1-h/y)) := by
    unfold missSlope
    have hu := sub_pos.mpr hy
    field_simp
  rw [he]
  exact logMiss_deriv hh hy

theorem missSlope_deriv (hh : 0 < h) (hy : h < y) :
    HasDerivAt (missSlope h) (h*((2-h)*y-h)/(y^2*(y-h)^2)) y := by
  have hp := hh.trans hy
  have hq := sub_pos.mpr ((div_lt_one hp).mpr hy)
  have hu := sub_pos.mpr hy
  have f : HasDerivAt (fun z : ℝ => 1-h/z) (h/y^2) y := by
    simpa [neg_div] using
      (((hasDerivAt_const y h).fun_div (hasDerivAt_id' y) hp.ne').const_sub (1:ℝ))
  have g : HasDerivAt (fun z : ℝ => h*(z-1)) h y := by
    simpa using (((hasDerivAt_id' y).sub_const 1).const_mul h)
  have k := (hasDerivAt_id' y).fun_mul ((hasDerivAt_id' y).sub_const h)
  have H := (f.log hq.ne').fun_add (g.fun_div k (mul_pos hp hu).ne')
  unfold missSlope
  convert H using 1
  field_simp
  ring

theorem missSlope_nonpos (hh : 0 < h) (hh' : h < 2)
    (hx : h < x) (hxy : x < y) (hs : missSlope h x ≤ 0) :
    missSlope h y ≤ 0 := by
  have hy := hx.trans hxy
  rcases le_or_gt h ((2-h)*y) with he|he
  · rw [← (logMiss_deriv' hh hy).deriv]
    exact logMiss_sign hh hy he
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (missSlope h)
    (fun z => h*((2-h)*z-h)/(z^2*(z-h)^2)) hxy
    (fun _ hw => (missSlope_deriv hh (hx.trans_le hw.1)).continuousAt.continuousWithinAt)
    (fun _ hw => missSlope_deriv hh (hx.trans hw.1))
  have hz₀ : (2-h)*z < h := (mul_lt_mul_of_pos_left hz.2 (sub_pos.mpr hh')).trans he
  have hn := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hh.le (sub_nonpos.mpr hz₀.le))
    (mul_nonneg (sq_nonneg z) (sq_nonneg (z-h)))
  rw [hz',div_le_iff₀ (sub_pos.mpr hxy),zero_mul] at hn
  exact (sub_nonpos.mp hn).trans hs

theorem logMiss_slides (hh : 0 < h) (hh' : h < 2)
    (hx : h < x) (hxy : x < y) (hyz : y ≤ z) (hzu : z < u)
    (hd : logMiss h y ≤ logMiss h x) : logMiss h u ≤ logMiss h z := by
  obtain ⟨b,hb,hb'⟩ := exists_hasDerivAt_eq_slope (logMiss h) (missSlope h) hxy
    (fun _ hw => (logMiss_deriv' hh (hx.trans_le hw.1)).continuousAt.continuousWithinAt)
    (fun _ hw => logMiss_deriv' hh (hx.trans hw.1))
  have hs : missSlope h b ≤ 0 := by
    rw [hb',div_le_iff₀ (sub_pos.mpr hxy),zero_mul]
    exact sub_nonpos.mpr hd
  have hz := (hx.trans hxy).trans_le hyz
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope (logMiss h) (missSlope h) hzu
    (fun _ hw => (logMiss_deriv' hh (hz.trans_le hw.1)).continuousAt.continuousWithinAt)
    (fun _ hw => logMiss_deriv' hh (hz.trans hw.1))
  have hi := missSlope_nonpos hh hh' (hx.trans hb.1) ((hb.2.trans_le hyz).trans hv.1) hs
  rw [hv',div_le_iff₀ (sub_pos.mpr hzu),zero_mul] at hi
  exact sub_nonpos.mp hi

end MathLab.Fill
