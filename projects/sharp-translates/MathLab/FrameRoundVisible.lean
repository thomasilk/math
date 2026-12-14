import MathLab.FrameRoundHidden

/-! If a real model has a little slack in its moment and coverage,
we can keep the aspect ratio exact and realize finite examples. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c m w q u : ℝ} {p s : ℚ} {t : ℕ}

theorem round_visible (hp : 0 < (p:ℝ)) (hs : 0 < (s:ℝ)) (hs' : (s:ℝ) < 1)
    (hq : 0 ≤ q) (hq' : q < 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : a ≤ 1)
    (hreal : (s:ℝ)*q = c*p) (hh : (1-(s:ℝ))*u = (a-c)*p)
    (hm : (s:ℝ)*q^2+(1-(s:ℝ))*u^2 < m*(p:ℝ)^2) (hw : (s:ℝ)*(1-(1-q)^t) < w) :
    hard a c m p t w := by
  have ha' := mul_le_of_le_one_left hp.le ha
  have ht : (s:ℝ)*q+(1-(s:ℝ))*u = a*p := by linarith only [hreal,hh]
  have hcap : (s:ℝ)*q ≤ (p:ℝ) := by
    linarith only [ht, ha',mul_nonneg (sub_nonneg.mpr hs'.le) hu]
  rcases hcap.eq_or_lt with he|hl
  · have hz : u = 0 := by
      exact le_antisymm (nonpos_of_mul_nonpos_right
        (by linarith only [ht,ha',he]) (sub_pos.mpr hs')) hu
    have hr : ((p/s:ℚ):ℝ) = q := by
      rw [Rat.cast_div,div_eq_iff hs.ne']
      linarith only [he]
    apply rational_model (R := s) (q := p/s) (u := 0)
    rw [hr,Rat.cast_zero,← hz]
    exact ⟨hp,hs.le,hs'.le,hq,hq'.le,hu,hu',ht.ge,ht.le.trans ha',hh.le,hm.le,hw⟩
  have f : ContinuousAt (fun z : ℝ => (s:ℝ)*z) q := by fun_prop
  have g : ContinuousAt (fun z : ℝ => (s:ℝ)*z^2+(1-(s:ℝ))*u^2) q := by fun_prop
  have j : ContinuousAt (fun z : ℝ => (s:ℝ)*(1-(1-z)^t)) q := by fun_prop
  obtain ⟨r,hr,hr',hcap',he,hw'⟩ := upper_rat ((eventually_lt_nhds hq').and
    ((f.eventually_lt continuousAt_const hl).and
    ((g.eventually_lt continuousAt_const hm).and (j.eventually_lt continuousAt_const hw))))
  have hmore : c*p < (s:ℝ)*r := hreal.symm.trans_lt (mul_lt_mul_of_pos_left hr hs)
  obtain ⟨v,hv,hv',hmass,hprice⟩ := shrink (P := p) rfl hs' ha' hu hh hmore hcap'
  have hb := sub_nonneg.mpr hs'.le
  refine rational_model (R := s) (q := r) (u := v)
    ⟨hp,hs.le,hs'.le,hq.trans hr.le,hr'.le,hv,hv'.trans hu',hmass,hprice,
      (mul_le_mul_of_nonneg_left hv' hb).trans hh.le,?_,hw'⟩
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv hv' 2) hb)).trans he.le

end Stars.Two

end MathLab.Fill
