import MathLab.FrameOptimalRate

/-! Convenient rates and the two original tolerances. -/
noncomputable section
namespace MathLab.Fill
open Real

theorem moment_balance {a c m r : ℝ} :
    (c-r*a)^2 - r*(1-r)*(m-a^2) = (1-r)*(c^2-r*m) + r*(a-c)^2 := by ring

/-- A simpler choice that does not use all of the trace information. -/
theorem easy_rate {a c m : ℝ} (hc : 0 < c) (hle : c ≤ a) (hm : a^2 < m) :
    AdmissibleRate a c m (c^2 / m) := by
  have ha := hc.trans_le hle
  have hm' := lt_of_le_of_lt (sq_nonneg a) hm
  have hr : 0 < c^2/m := by positivity
  have h₁ : c*a < m := (mul_le_mul_of_nonneg_right hle ha.le).trans_lt (by rwa [← sq])
  refine ⟨hc,hle,hr,(div_lt_one hm').mpr ((pow_le_pow_left₀ hc.le hle 2).trans_lt hm),?_,?_⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hm']
    linarith only [mul_lt_mul_of_pos_left h₁ hc]
  · rw [← sub_nonneg, moment_balance, div_mul_cancel₀ _ hm'.ne', sub_self, mul_zero, zero_add]
    exact mul_nonneg hr.le (sq_nonneg _)

theorem easy_vs_sharp {a c m : ℝ} (hc : 0 < c) (hle : c ≤ a) (hm : a^2 < m) :
    c^2 / m ≤ rate a c m ∧ (c^2/m = rate a c m ↔ a = c) := by
  obtain ⟨H,he⟩ := sharp_rate hc hle hm
  have hp := sub_pos.mpr H.proper
  have hm' := lt_of_le_of_lt (sq_nonneg a) hm
  have hi := @moment_balance a c m (rate a c m)
  rw [← he, sub_self] at hi
  have h : (1-rate a c m)*(c^2-rate a c m*m) ≤ 0 := by
    linarith only [hi,mul_nonneg H.fraction.le (sq_nonneg (a-c))]
  refine ⟨(div_le_iff₀ hm').mpr (sub_nonpos.mp (nonpos_of_mul_nonpos_right h hp)),?_⟩
  rw [div_eq_iff hm'.ne']
  constructor
  · intro h'
    rw [h',sub_self,mul_zero,zero_add] at hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hi.symm).resolve_left H.fraction.ne'))
  · intro h'
    have hz : (a-c)^2 = 0 := by rw [h',sub_self,zero_pow (by decide : 2 ≠ 0)]
    rw [hz,mul_zero,add_zero] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hp.ne')

theorem raw_rate {x : ℝ} (hx : 0 < x) (hb : x ≤ 1/16) :
    let a := 1-5*x
    let c := a-x^2
    let m := 1+9*x
    let r := c^2/m
    AdmissibleRate a c m r ∧ 1/2 ≤ a ∧ r ≤ c ∧ 1-19*x ≤ r := by
  dsimp only
  have hc : 0 < 1-5*x-x^2 := by nlinarith
  have hm : 1 < 1+9*x := by linarith
  have hm' : 0 < 1+9*x := by linarith
  have hl : 1-5*x-x^2 ≤ 1-5*x := sub_le_self _ (sq_nonneg _)
  refine ⟨easy_rate hc hl (by nlinarith),by linarith,?_,?_⟩
  · rw [div_le_iff₀ hm', sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  · rw [le_div_iff₀ hm']
    linarith only [sq_nonneg x, pow_nonneg hx.le 3, pow_nonneg hx.le 4]

end MathLab.Fill
