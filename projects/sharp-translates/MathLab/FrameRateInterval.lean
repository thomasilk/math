import MathLab.FrameRateSimple

/-! Simple bounds on the smaller root suffice to determine the sharp
asymptotic coefficients. Here x will be the reciprocal fourth power. -/
noncomputable section
namespace MathLab.Fill
open Real

theorem upper_rate {a c m : ℝ} (hc : 0 < c) (hle : c ≤ a) (hm : a^2 < m) :
    rate a c m * m ≤ a^2 := by
  obtain ⟨H,he⟩ := sharp_rate hc hle hm
  let r := rate a c m
  have hh : (c-r*a)^2 ≤ (a-r*a)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr H.slope.le) (by linarith only [hle]) 2
  apply le_of_mul_le_mul_left _ (sub_pos.mpr H.proper)
  unfold r at hh
  linarith only [hh,he]

structure Raw (x a c m r : ℝ) : Prop where
  positive : 0 < x
  full : 1/2 ≤ a
  full' : a ≤ 1
  input : 0 < c
  input' : c ≤ a
  ceiling : a^2 < m
  eq : r = rate a c m
  fraction : 0 < r
  proper : r < 1
  lower : 1-19*x ≤ r
  upper : r ≤ 1-19*x+196*x^2
  speed : r ≤ c
  speed' : c ≤ r*(1+21*x)

theorem raw_sandwich {x : ℝ} (hx : 0 < x) (hb : x ≤ 1/16) :
    let a := 1-5*x
    let c := a-x^2
    let m := 1+9*x
    Raw x a c m (rate a c m) := by
  let a := 1-5*x
  let c := a-x^2
  let m := 1+9*x
  let r := rate a c m
  obtain ⟨H,h₁,_,h₃⟩ := raw_rate hx hb
  have hc : 0 < c := H.positive
  have hca : c ≤ a := H.le
  have hm : a^2 < m := by unfold a m; nlinarith
  have hm' : 0 < m := (sq_nonneg _).trans_lt hm
  have hv := (sharp_rate hc hca hm).1
  have hv₁ : r*m ≤ a^2 := upper_rate hc hca hm
  have hv₂ : c^2/m ≤ r := (easy_vs_sharp hc hca hm).1
  have hr : r ≤ 1-19*x+196*x^2 := by
    apply le_of_mul_le_mul_right _ hm'
    refine hv₁.trans ?_
    unfold a m
    linarith only [pow_nonneg hx.le 3]
  have hs : r ≤ c := by
    apply le_of_mul_le_mul_right _ hm'
    refine hv₁.trans ?_
    unfold c a m
    have hh : 9*x^2+71*x ≤ 14 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh hx.le]
  have hs' : c ≤ r*(1+21*x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv₂ (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hm', sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    unfold c a m
    have hh : 21*x^2+106*x ≤ 7 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh hx.le]
  exact ⟨hx,h₁,by linarith only [hx],hc,hca,hm,rfl,hv.fraction,hv.proper,h₃.trans hv₂,hr,hs,hs'⟩

end MathLab.Fill
