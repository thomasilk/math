module

public import MathLab.OuterVelocity

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


namespace Point
variable {t x : ℂ} (p : Point t) (w : Point x)

theorem ratio_v : p.ratio * p.v = p.u := div_mul_cancel₀ _ p.v_ne

theorem add_ratio : (1+p.ratio) * p.v = 1 := by
  rw [add_mul,one_mul,p.ratio_v,add_comm,p.total]

theorem ratio_ne : p.ratio ≠ 0 := div_ne_zero p.u_ne p.v_ne

theorem add_ratio_ne : 1+p.ratio ≠ 0 :=
  left_ne_zero_of_mul (p.add_ratio ▸ one_ne_zero)

theorem du_rate (d : Delta) : d p.u / p.u = rate d t := by
  rw [p.du,u,mul_div_mul_left _ _ p.ha]
  rfl

theorem dv_rate (d : Delta) : d p.v / p.v = rate d p.y := by
  rw [p.dv,v,mul_div_mul_left _ _ p.hb]
  rfl

theorem rate_y (d : Delta) : rate d p.y = - rate d t * p.ratio := by
  rw [← p.dv_rate,← p.du_rate,p.paired,ratio]
  have := p.u_ne
  have := p.v_ne
  field_simp

theorem ratio_deriv (d : Delta) : d p.ratio = rate d t * p.ratio * (1 + p.ratio) := by
  have h := congrArg d p.ratio_v
  rw [d.leibniz,p.paired,smul_eq_mul,smul_eq_mul] at h
  apply mul_right_cancel₀ p.v_ne
  rw [mul_right_comm _ (1+p.ratio),mul_assoc (rate d t),p.ratio_v,← p.du_rate,
    div_mul_cancel₀ _ p.u_ne]
  linear_combination h

theorem same_ratio (h : w.ratio = p.ratio) : w.u = p.u := by
  have hv := w.add_ratio
  rw [h] at hv
  have he := mul_left_cancel₀ p.add_ratio_ne (hv.trans p.add_ratio.symm)
  rw [← w.ratio_v,← p.ratio_v,he,h]

theorem inverse_ratio (h : w.ratio = -1-p.ratio) : w.u * p.u = 1 := by
  have h1 : 1+p.ratio = -w.ratio := by rw [h];ring
  have h2 : 1+w.ratio = -p.ratio := by rw [h];ring
  have e1 := p.add_ratio
  have e2 := w.add_ratio
  rw [h1,neg_mul,neg_eq_iff_eq_neg] at e1
  rw [h2,neg_mul,neg_eq_iff_eq_neg] at e2
  calc
    _ = (w.ratio * p.v) * (p.ratio * w.v) := by rw [← w.ratio_v,← p.ratio_v];ring
    _ = 1 := by rw [e1,e2];ring

end Point

end MathLab.Outer

