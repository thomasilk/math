import MathLab.FrameRateInterval

/-! The worst missed fraction and its uniform two-sided estimate. -/
noncomputable section
namespace MathLab.Fill
open Real

variable {x a c m r L : ℝ}

def loss (c r L : ℝ) : ℝ := 1-r*(1-exp (-(L*c/r)))

theorem Raw.low (H : Raw x a c m r) (hL : 0 ≤ L) :
    19*x + exp (-L) - (196*x^2 + (19+21*L)*x*exp (-L)) ≤ loss c r L := by
  have hx := H.positive
  have hr := H.fraction
  have h₁ : L*c/r ≤ L*(1+21*x) := by
    rw [div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left H.speed' hL]
  have h₂ : exp (-L)*exp (-(21*L*x)) ≤ exp (-(L*c/r)) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [h₁])
  have h₃ : 1-21*L*x ≤ exp (-(21*L*x)) := by
    linarith only [add_one_le_exp (-(21*L*x))]
  have h₄ : 1-(19+21*L)*x ≤ r*exp (-(21*L*x)) := by
    linarith only [mul_le_mul_of_nonneg_left h₃ hr.le,
      mul_le_mul_of_nonneg_right H.proper.le (mul_nonneg hL hx.le), H.lower]
  unfold loss
  linarith only [H.upper,mul_le_mul_of_nonneg_left h₂ hr.le,
    mul_le_mul_of_nonneg_left h₄ (exp_pos (-L)).le]

theorem Raw.high (H : Raw x a c m r) (hL : 0 ≤ L) : loss c r L ≤ 19*x + exp (-L) := by
  have h₁ : L ≤ L*c/r := (le_div_iff₀ H.fraction).mpr
    (mul_le_mul_of_nonneg_left H.speed hL)
  have he : r*exp (-(L*c/r)) ≤ exp (-L) :=
    (mul_le_of_le_one_left (exp_pos _).le H.proper.le).trans (exp_le_exp.mpr (neg_le_neg h₁))
  unfold loss
  linarith only [H.lower,he]

/-- At every large enough scale, the parameter governing the width
of the bracket is independent of the copy budget. -/
theorem Raw.bracket (H : Raw x a c m r) (hL : 0 < L) :
    19-196*x-84/L ≤ (loss c r L-exp (-L))/x ∧ (loss c r L-exp (-L))/x ≤ 19 := by
  have he : (19+21*L)*exp (-L) ≤ 84/L := by
    have hh := add_one_le_exp (L/2)
    have hh' := pow_le_pow_left₀ (by linarith : 0 ≤ L/2+1) hh 2
    rw [← exp_nat_mul,Nat.cast_ofNat,show 2*(L/2)=L by ring] at hh'
    rw [exp_neg,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (exp_pos _) hL).mpr (by linarith only [hh',hL])
  rw [le_div_iff₀ H.positive,div_le_iff₀ H.positive]
  constructor
  · linarith only [H.low hL.le,mul_le_mul_of_nonneg_right he H.positive.le]
  · linarith only [H.high hL.le]

end MathLab.Fill
