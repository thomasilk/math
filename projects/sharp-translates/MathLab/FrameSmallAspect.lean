import MathLab.FrameExact
import MathLab.FrameBudgetProportion

/-! Arbitrarily small aspect ratios make the integer budget approach
the continuous exponential bound. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c m p r L w : ℝ} {t : ℕ}

theorem log_cost (h : p < 1) :
    -(p/(1-p)) ≤ log (1-p) := by
  have hp := sub_pos.mpr h
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  have he : (1-p)⁻¹-1 = p/(1-p) := by field_simp; ring
  linarith only [hh,he]

theorem survival_price (hc : 0 < c) (hp : 0 < p) (hr : c*p < r) (ht : t*p ≤ L) :
    exp (-(L*c/(r-c*p))) ≤ (1-c*p/r)^t := by
  have hcp := mul_pos hc hp
  have h₀ := hcp.trans hr
  have h₁ := sub_pos.mpr hr
  have h₂ := (div_lt_one h₀).mpr hr
  have he : (c*p/r)/(1-c*p/r) = c*p/(r-c*p) := by
    have h₃ := sub_pos.mpr h₂
    field_simp
  have hi := log_cost h₂
  rw [he] at hi
  rw [← le_log_iff_exp_le (pow_pos (sub_pos.mpr h₂) t),log_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg t))
  rw [mul_neg,neg_le_neg_iff,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right ht hc.le]) h₁.le

theorem small_ratio (c : ℝ) (hr : 0 < r)
    (hw : r*(1-exp (-(L*c/r))) < w) (a : ℝ) :
    ∃ p : ℚ, 0 < (p:ℝ) ∧ a*p ≤ 1 ∧ c*p < r ∧ r*(1-exp (-(L*c/(r-c*p)))) < w := by
  have ha : ContinuousAt (fun p : ℝ => a*p) 0 := by fun_prop
  have hb : ContinuousAt (fun p : ℝ => c*p) 0 := by fun_prop
  have hh : ContinuousAt (fun p : ℝ => r*(1-exp (-(L*c/(r-c*p))))) 0 := by
    fun_prop (disch := simp [hr.ne'])
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := upper_rat ((ha.eventually_lt (continuousAt_const (y := 1)) (by simp)).and
    ((hb.eventually_lt (continuousAt_const (y := r)) (by simpa using hr)).and
    (hh.eventually_lt (continuousAt_const (y := w)) (by simpa using hw))))
  exact ⟨p,hp,h₁.le,h₂,h₃⟩

end Stars.Two

end MathLab.Fill
