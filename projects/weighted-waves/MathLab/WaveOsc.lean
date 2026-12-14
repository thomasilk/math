module

public import MathLab.WaveBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Real numerators for the slice transforms. The derivative identity below
lets us put zeros between zeros by Rolle's theorem. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

def osc : ℕ → ℝ → ℝ
  | 0, t => Real.sin t
  | 1, t => 2 * Real.sin t - 2*t*Real.cos t
  | n+2, t => (4*(n:ℝ)+6)*osc (n+1) t - 4*t^2*osc n t

theorem osc_next (n : ℕ) (t : ℝ) :
    osc (n+2) t = (4*(n:ℝ)+6)*osc (n+1) t - 4*t^2*osc n t := by rw [osc]

theorem osc_res (n : ℕ) (t : ℝ) :
    residual n (2*I*t) = 2*I*exp (t*I)*↑(osc n t) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [residual,P,osc,mul_one,ofReal_sin,sin]
    have he : exp (2*I*t) = exp (t*I)*exp (t*I) := by rw [← exp_add];congr 1;ring
    rw [he,neg_mul,exp_neg]
    have hu := exp_ne_zero (t*I)
    have hi := I_ne_zero
    field_simp
    ring_nf
    rw [I_sq]
    ring
  | one =>
    simp only [residual,P,osc,ofReal_sub,ofReal_mul,ofReal_ofNat,ofReal_sin,ofReal_cos,sin,cos]
    have he : exp (2*I*t) = exp (t*I)*exp (t*I) := by rw [← exp_add];congr 1;ring
    rw [he,neg_mul,exp_neg]
    have hu := exp_ne_zero (t*I)
    have hi := I_ne_zero
    field_simp
    ring_nf
    rw [I_sq]
    ring
  | more n h₀ h₁ =>
    rw [residual_step,h₀,h₁,osc_next]
    push_cast
    rw [mul_pow (2*I),mul_pow 2,I_sq]
    ring

theorem osc_slice (n : ℕ) {t : ℝ} (ht : 0 < t) :
    evenPart n (2*I*t) = 0 ↔ osc n t = 0 := by
  rw [slice_test (mul_ne_zero twoI_ne (ofReal_ne_zero.mpr ht.ne')),← sub_eq_zero,
    ← residual,osc_res,mul_eq_zero_iff_left (mul_ne_zero twoI_ne (exp_ne_zero _)),ofReal_eq_zero]

theorem osc_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (osc (n+1)) (2*t*osc n t) t := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have hh := ((Real.hasDerivAt_sin t).const_mul 2).sub
      (((hasDerivAt_id' t).const_mul 2).mul (Real.hasDerivAt_cos t))
    convert hh using 1
    · ext
      simp [Pi.sub_apply,Pi.mul_apply,osc]
    simp only [osc]
    ring
  | one =>
    have hd := ((Real.hasDerivAt_sin t).const_mul 2).sub
      (((hasDerivAt_id' t).const_mul 2).mul (Real.hasDerivAt_cos t))
    have hh := (hd.const_mul 6).sub ((((hasDerivAt_id' t).pow 2).const_mul 4).mul
      (Real.hasDerivAt_sin t))
    convert hh using 1
    · ext
      simp [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,osc]
    simp only [osc,Pi.pow_apply]
    ring
  | more n h₀ h₁ =>
    have hh := (h₁.const_mul (4*((n:ℝ)+1)+6)).sub
      ((((hasDerivAt_id' t).pow 2).const_mul 4).mul h₀)
    convert hh using 1
    · ext
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,osc_next,Nat.cast_succ]
    simp only [osc_next,Pi.pow_apply]
    ring

end MathLab.Waves

