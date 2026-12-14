module

public import MathLab.OuterPoints

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ} {t : ℂ}

namespace Point

variable (p : Point t)

/-- Two simultaneous eigenvectors of a derivation adding to 1 must
both have eigenvalue zero, provided the eigenvalues are constants. -/
theorem cancel_rates (d : Delta) {a b : ℂ} (ha : d a = 0) (hb : d b = 0)
    (hu : d p.u = a * p.u) (hv : d p.v = b * p.v) : a = 0 ∧ b = 0 := by
  have h := p.pair d
  rw [hu,hv] at h
  have h' := congrArg d h
  rw [map_add,d.leibniz,d.leibniz,ha,hb,hu,hv,map_zero] at h'
  simp only [smul_eq_mul] at h'
  have h'' : a * (a - b) * p.u = 0 := by linear_combination h' - b*h
  have hz : a = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h'').resolve_right p.u_ne) with hz|hz
    · exact hz
    rw [← sub_eq_zero.mp hz,← mul_add,p.total,mul_one] at h
    exact h
  rw [hz,zero_mul,zero_add] at h
  exact ⟨hz,(mul_eq_zero.mp h).resolve_right p.v_ne⟩

/-- In a rigid field a nondegenerate sum as in the equation forces
both exponential inputs to be in the old partial domain. -/
theorem collapse (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : t ∈ K) :
    t ∈ M ∧ p.y ∈ M := by
  have stop (f : ℂ →ₗ[ℚ] ℚ) (hf : M ≤ f.ker) : f t = 0 ∧ f p.y = 0 := by
    obtain ⟨d,_,he,_⟩ := r.prescribe hd ((Algebra.linearMap ℚ ℂ).comp f) (by
      intro x hx
      rw [LinearMap.comp_apply,LinearMap.mem_ker.mp (hf hx),map_zero])
    have h1 : d p.u = -(f t : ℂ)*p.u := by
      rw [p.du,he _ ht]
      change p.a * (-(f t : ℂ) * exp t) = -(f t : ℂ)*(p.a * exp t)
      ring
    have h2 : d p.v = -(f p.y : ℂ)*p.v := by
      rw [p.dv,he _ (p.y_over hk ht)]
      change p.b * (-(f p.y : ℂ) * exp p.y) = -(f p.y : ℂ)*(p.b * exp p.y)
      ring
    have ⟨hu,hv⟩ := p.cancel_rates d (by rw [map_neg,kill_rat,neg_zero])
      (by rw [map_neg,kill_rat,neg_zero]) h1 h2
    exact ⟨Rat.cast_eq_zero.mp (neg_eq_zero.mp hu), Rat.cast_eq_zero.mp (neg_eq_zero.mp hv)⟩
  constructor
  · by_contra hn
    obtain ⟨f,h,g⟩ := Submodule.exists_le_ker_of_notMem hn
    exact h (stop f g).1
  · by_contra hn
    obtain ⟨f,h,g⟩ := Submodule.exists_le_ker_of_notMem hn
    exact h (stop f g).2

end Point

end MathLab.Outer

