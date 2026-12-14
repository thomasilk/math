module

public import MathLab.OuterPoints

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


/-- Affine relations between two logistic trajectories. The ordinary
derivative is replaced here by an arbitrary field derivation. -/
theorem logistic (d : Delta) {R S q a b : ℂ} (hqn : q ≠ 0) (hsn : d S ≠ 0)
    (hq : d q = 0) (ha : d a = 0) (hb : d b = 0)
    (hr : d R = R * (1+R)) (hs : d S = q * S * (1+S)) (he : q * S = -a + b * R) :
    (q = 1 ∧ S = R ∨ q = -1 ∧ S = -1 - R) ∧ q = 1+a+a := by
  have h1 : q * d S = b * d R := by
    have h := congrArg d he
    rw [d.leibniz,map_add,map_neg,d.leibniz,hq,ha,hb,smul_zero,smul_zero,
      add_zero,add_zero,neg_zero,zero_add,smul_eq_mul,smul_eq_mul] at h
    exact h
  have accR : d (d R) = d R * (1+R+R) := by
    have h := congrArg d hr
    rw [d.leibniz,map_add,d.map_one_eq_zero,zero_add,smul_eq_mul,smul_eq_mul] at h
    linear_combination h
  have accS : d (d S) = d S * (q*(1+S+S)) := by
    have h := congrArg d hs
    rw [d.leibniz,d.leibniz,map_add,d.map_one_eq_zero,hq,zero_add,smul_zero,add_zero] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  have h3 : q*(1+S+S) = 1+R+R := by
    have h2 := congrArg d h1
    rw [d.leibniz,d.leibniz,hq,hb,accS,accR,smul_zero,smul_zero,add_zero,add_zero,
      smul_eq_mul,smul_eq_mul] at h2
    apply mul_left_cancel₀ (mul_ne_zero hqn hsn)
    linear_combination h2 - (1+R+R)*h1
  have h5 : q * d S = d R := by
    have h4 := congrArg d h3
    rw [d.leibniz,hq,smul_zero,add_zero,smul_eq_mul] at h4
    simp only [map_add,d.map_one_eq_zero,zero_add] at h4
    linear_combination (1/2 : ℂ)*h4
  have hn : d R ≠ 0 := h5 ▸ mul_ne_zero hqn hsn
  have hb1 : b = 1 := by
    apply mul_right_cancel₀ hn
    rw [one_mul,← h1,h5]
  rw [hb1] at he
  refine ⟨?_,by linear_combination h3 - 2*he⟩
  rw [hs,hr] at h5
  have h6 : (q-1)*(q+1)=0 := by
    linear_combination (q*(1+S+S)+(1+R+R))*h3 - 4*h5
  rcases mul_eq_zero.mp h6 with hp|hn
  · have hu := sub_eq_zero.mp hp
    rw [hu] at h3
    exact Or.inl ⟨hu,by linear_combination (1/2 : ℂ)*h3⟩
  · have hu := eq_neg_of_add_eq_zero_left hn
    rw [hu] at h3
    exact Or.inr ⟨hu,by linear_combination (-1/2 : ℂ)*h3⟩

end MathLab.Outer

