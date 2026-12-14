module

public import MathLab.FieldMoments

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι : Type} {z : ι → ℂ}

/-- The logarithmic derivative of an affine form evolves by a quadratic law. -/
theorem derivative_rate (d : fixed) {a : ℂ} (ha : d.val (exp a) ∈ Liouvillian) :
    d.val (rate d.val a) = -(rate d.val a)^2 := by
  change d.val (d.val (exp a) / exp a) = -(d.val (exp a) / exp a)^2
  rw [d.val.leibniz_div, fixed_apply d ha, smul_zero, zero_sub, smul_eq_mul, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- A direction with constant velocities and a unique nonzero relative
velocity rules out any relation involving the selected coordinate. -/
theorem direction_test
    (move : ∀ j, ∃ d : fixed, (∀ i, d.val (exp (z i)) ∈ Liouvillian) ∧
      rate d.val (z j) ≠ 0 ∧ ∀ i, i ≠ j → rate d.val (z i) ≠ rate d.val (z j)) :
    IndependentMod Liouvillian.toSubmodule z := by
  apply independentMod_iff.mpr
  intro T m hm j hj
  obtain ⟨d,h,hj',hs⟩ := move j
  have he : rate d.val (∑ i ∈ T, m i • z i) = 0 :=
    div_eq_zero_iff.mpr (Or.inl (fixed_apply d ((Liouvillian_complete.2 _).mp hm)))
  rw [map_sum] at he
  simp only [map_zsmul] at he
  exact test_isolate (y := rate d.val ∘ z) (m := m) d.val
    (fun i => derivative_rate d (h i)) he hj hj' hs

/-- Projectively different affine forms with a moving direction at each
coordinate have algebraically independent logarithms. -/
theorem projective (hd : Discrepancy) (hz : ∀ i, exp (z i) ∈ A)
    (sep : ∀ i j, i ≠ j → exp (z i) / exp (z j) ∉ Liouvillian)
    (move : ∀ j, ∃ d : fixed, (∀ i, d.val (exp (z i)) ∈ Liouvillian) ∧ d.val (exp (z j)) ≠ 0) :
    AlgebraicIndependent Liouvillian z := by
  apply (log_iff hd hz).mpr
  apply direction_test
  intro j
  obtain ⟨d,h,hj⟩ := move j
  refine ⟨d,h,div_ne_zero hj (exp_ne_zero _),fun i hij he => sep i j hij ?_⟩
  change d.val (exp (z i)) / exp (z i) = d.val (exp (z j)) / exp (z j) at he
  have hh : exp (z i) / exp (z j) = d.val (exp (z i)) / d.val (exp (z j)) := by
    rw [div_eq_div_iff (exp_ne_zero _) hj, mul_comm]
    exact ((div_eq_div_iff (exp_ne_zero _) (exp_ne_zero _)).mp he).symm
  rw [hh]
  exact Liouvillian.div_mem (h i) (h j)

end MathLab.ClosedTuples

