module

public import MathLab.OuterExtend

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {t x : ℂ} {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}

theorem eval_deriv (P : ℂ[X]) : (derivative P).eval 0 = P.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]
  simp

namespace Point
variable (p : Point t) (w : Point x)

/-- If a second solution already appears after the first, then over
the old field it can only be affine in the first solution. -/
theorem linearize (r : Rigid M K) (hk : Full K) (ht : t ∉ K)
    (hx : x ∉ K) {c d : ℂ} (hc : c ∈ M) (hd : d ∈ M) {q z a b : ℚ}
    (h : x = c + q • t + z • p.y) (g : w.y = d + a • t + b • p.y) :
    z = 0 ∧ q ≠ 0 ∧
    w.P.comp (C c+C (q : ℂ)*X) = C d+C (a : ℂ)*X+C (b : ℂ)*p.P := by
  have he := (w.alg.mono (numbers_le hk)).compose
    (over_expression (p.alg.mono (numbers_le hk)) (r.inside hc) q z)
  have hu := over_expression (p.alg.mono (numbers_le hk)) (r.inside hd) a b
  have hh := he.eq_of_eval hu hk ht (by
    simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X]
    rw [Rat.smul_def,Rat.smul_def] at h g
    change w.P.eval (c + (q : ℂ)*t + (z : ℂ)*p.y) = _
    rw [← h]
    exact g)
  have hz : z = 0 := by
    by_contra hn
    have hdg := high_bound p.high d (a : ℂ) (b : ℂ)
    rw [← hh,natDegree_comp,high_degree p.high _ _ (Rat.cast_ne_zero.mpr hn)] at hdg
    have hle : 2 * p.P.natDegree ≤ p.P.natDegree := (Nat.mul_le_mul_right _ w.high).trans hdg
    have := p.high
    omega
  rw [hz,zero_smul,add_zero] at h
  rw [hz,Rat.cast_zero,map_zero,zero_mul,add_zero] at hh
  refine ⟨hz,fun h0 => ?_,hh⟩
  rw [h0,zero_smul,add_zero] at h
  exact hx (h.symm ▸ r.inside hc : x ∈ K)

/-- The constant term in the affine change is algebraic. -/
theorem offset {c d : ℂ} {q a b : ℚ} (hq : q ≠ 0)
    (h : w.P.comp (C c+C (q : ℂ)*X) = C d+C (a : ℂ)*X+C (b : ℂ)*p.P) :
    c ∈ Numbers ∧ (q : ℂ)*(derivative w.P).eval c = a := by
  have he := congrArg (fun f : ℂ[X] => (derivative f).eval 0) h
  simp only [derivative_comp,derivative_add,derivative_C,derivative_mul,derivative_X,
    zero_mul,zero_add,mul_one,eval_mul,eval_add,eval_comp,eval_X,eval_C,mul_zero,add_zero] at he
  rw [eval_deriv,p.flat,mul_zero,add_zero] at he
  refine ⟨?_,he⟩
  by_contra hn
  have eq : (derivative w.P).eval c = (a : ℂ)/(q : ℂ) := by
    exact (eq_div_iff (Rat.cast_ne_zero.mpr hq)).mpr ((mul_comm _ _).trans he)
  have hu := w.alg.deriv.eq_of_eval (Over.const
    (Numbers.div_mem (rational_in _ a) (rational_in _ q))) numbers_full hn (eq.trans (eval_C).symm)
  have hh := congrArg Polynomial.natDegree hu
  rw [natDegree_derivative,natDegree_C] at hh
  have := w.high
  omega

end Point

end MathLab.Outer

