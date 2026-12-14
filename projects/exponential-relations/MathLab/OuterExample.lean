module

public import MathLab.OuterGround
public import MathLab.CycleExample

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


def level (n : ℕ) (x : ℝ) := Real.exp x + Real.exp (x^n)

theorem level_strict (n : ℕ) {x y : ℝ} (h : 0 ≤ x) (hxy : x < y) :
    level n x < level n y :=
  add_lt_add_of_lt_of_le (Real.exp_lt_exp.mpr hxy)
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ h hxy.le n))

/-- Every real level above two has one positive preimage. -/
theorem positive_power {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 2 < c) :
    ∃! x : ℝ, 0 < x ∧ Real.exp x + Real.exp (x^n) = c := by
  let f := level n
  have hm {x y : ℝ} (h : 0 < x) (hxy : x < y) : f x < f y := level_strict n h.le hxy
  have h0 : 0 < c := by linarith
  have ht : Continuous f := by unfold f level; fun_prop
  have hl : f 0 < c := by simp [f,level,show n ≠ 0 by omega]; linarith
  have hr : c < f c := by
    unfold f level
    linarith [Real.add_one_lt_exp h0.ne',Real.exp_pos (c^n)]
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo h0.le ht.continuousOn
    (show c ∈ Set.Ioo (f 0) (f c) from ⟨hl,hr⟩)
  refine ⟨x,⟨hx.1,he⟩,fun y ⟨hy,h⟩ => ?_⟩
  change f y = c at h
  rcases lt_trichotomy y x with g|g|g
  · exact ((hm hy g).ne (h.trans he.symm)).elim
  · exact g
  · exact ((hm hx.1 g).ne (he.trans h.symm)).elim

theorem positive_root {c : ℝ} (hc : 2 < c) :
    ∃! x : ℝ, 0 < x ∧ Real.exp x + Real.exp (x^2) = c := positive_power (le_refl 2) hc

def power_point {t c : ℂ} {n : ℕ} (hn : 2 ≤ n) (ht : t ≠ 0) (hc : c ∈ Numbers)
    (hz : c ≠ 0) (h : exp t + exp (t^n) = c) : Point t := by
  have ha := Numbers.inv_mem hc
  have hu := inv_ne_zero hz
  refine ⟨ht,c⁻¹,c⁻¹,ha,ha,hu,hu,X^n,?_,?_,?_,?_⟩
  · exact ⟨X^n,by rw [Polynomial.map_pow,Polynomial.map_X]⟩
  · rwa [natDegree_X_pow]
  · simp [coeff_X_pow,show 1 ≠ n by omega]
  · rw [eval_pow,eval_X,← mul_add,h,inv_mul_cancel₀ hz]

theorem sum_root {t c : ℂ} {n : ℕ} (hn : 2 ≤ n) (ht : t ≠ 0) (hc : c ∈ Numbers)
    (hz : c ≠ 0) (h : exp t + exp (t^n) = c) : t ∈ roots :=
  ⟨power_point hn ht hc hz h⟩

theorem three {x : ℝ} (hx : 0 < x) (he : Real.exp x + Real.exp (x^2) = 3) :
    (x : ℂ) ∈ roots := by
  have ha := congrArg Complex.ofReal he
  rw [Complex.ofReal_add,Complex.ofReal_exp,Complex.ofReal_exp,Complex.ofReal_pow] at ha
  have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
  rw [h3] at ha
  exact sum_root (le_refl 2) (Complex.ofReal_ne_zero.mpr hx.ne') (ofNat_mem _ _) (by norm_num) ha

theorem three_outside (hd : Discrepancy) {x : ℝ} (hx : 0 < x)
    (he : Real.exp x + Real.exp (x^2) = 3) : (x : ℂ) ∉ L := by
  obtain ⟨p⟩ := three hx he
  exact p.outside_L hd

end MathLab.Outer

