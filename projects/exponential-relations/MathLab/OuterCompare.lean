module

public import MathLab.OuterRatio
public import MathLab.OuterLogistic

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {t x : ℂ} {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}

namespace Point
variable (p : Point t) (w : Point x)

theorem compare (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : t ∉ K)
    {c e : ℂ} (hc : c ∈ M) (he : e ∈ M) {q a b : ℚ} (hq : q ≠ 0)
    (h : x = c + q • t) (g : w.y = e + a • t + b • p.y) :
    (((q : ℂ) = 1 ∧ w.ratio = p.ratio) ∨ ((q : ℂ) = -1 ∧ w.ratio = -1-p.ratio)) ∧
    (q : ℂ) = 1 + (a : ℂ) + a := by
  obtain ⟨D,_,hu⟩ := (p.readings hd r hk ht).1 0 (exp t)
  let d := D.val
  have hr (z : ℂ) (hz : z ∈ M) : rate d z = 0 := by
    show d (exp z) / exp z = 0
    exact (congrArg (· / exp z) (still_apply D (r.outputs z hz))).trans (zero_div _)
  have ht' : rate d t = 1 := by
    change D.val (exp t) / exp t = 1
    rw [hu,div_self (exp_ne_zero _)]
  have hx' : rate d x = (q : ℂ) := by
    rw [h,map_add,map_rat_smul,hr _ hc,ht',Rat.smul_def,zero_add,mul_one]
  have hy := w.rate_y d
  rw [g,map_add,map_add,map_rat_smul,map_rat_smul,hr _ he,p.rate_y,ht',hx',
    Rat.smul_def,Rat.smul_def] at hy
  have eq : (q : ℂ)*w.ratio = -(a : ℂ) + (b : ℂ)*p.ratio := by linear_combination hy
  have hu' := p.ratio_deriv d
  have hv' := w.ratio_deriv d
  rw [ht',one_mul] at hu'
  rw [hx'] at hv'
  have hq' : (q : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hh : d w.ratio ≠ 0 :=
    hv'.symm ▸ mul_ne_zero (mul_ne_zero hq' w.ratio_ne) w.add_ratio_ne
  exact logistic d hq' hh (kill_rat d _) (kill_rat d _) (kill_rat d _) hu' hv' eq

theorem offset_exp {c : ℂ} {q : ℚ} (h : x = c + q • t)
    (hs : ((q : ℂ) = 1 ∧ w.ratio = p.ratio) ∨
          ((q : ℂ) = -1 ∧ w.ratio = -1-p.ratio)) : exp c ∈ Numbers := by
  rw [Rat.smul_def] at h
  rcases hs with ⟨hq,hr⟩|⟨hq,hr⟩
  · have hu := p.same_ratio w hr
    rw [hq,one_mul] at h
    rw [u,u,congrArg exp h,exp_add,← mul_assoc] at hu
    have hh := mul_right_cancel₀ (exp_ne_zero _) hu
    have he : exp c = p.a / w.a :=
      (eq_div_iff w.ha).mpr ((mul_comm _ _).trans hh)
    exact he.symm ▸ Numbers.div_mem p.a_alg w.a_alg
  · have hu := p.inverse_ratio w hr
    rw [hq,neg_one_mul] at h
    have hv : exp c * (w.a*p.a) = 1 := by
      calc
        _ = w.a * exp x * (p.a * exp t) := by
          rw [congrArg exp h,exp_add,exp_neg]
          have := exp_ne_zero t
          field_simp
        _ = 1 := hu
    have he := (eq_div_iff (mul_ne_zero w.ha p.ha)).mpr hv
    exact he.symm ▸ Numbers.div_mem Numbers.one_mem (Numbers.mul_mem w.a_alg p.a_alg)

end Point

end MathLab.Outer

