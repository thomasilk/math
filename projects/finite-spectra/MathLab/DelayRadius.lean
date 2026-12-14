import MathLab.Exceptional

/-! A quasinilpotent positive power already makes the operator quasinilpotent. The argument works in a Banach algebra. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem quasi_of_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {T : A} {d : ℕ} (h : Quasi (T^d)) : Quasi T := by
  apply Quasi.of_invertible
  intro z
  let a := z • T
  have hc : Commute (1-a) (∑ i ∈ Finset.range d, a^i) := by
    change (1-a) * (∑ i ∈ Finset.range d, a^i) = (∑ i ∈ Finset.range d, a^i) * (1-a)
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_mul, one_mul, mul_sub, mul_one, ← pow_succ, ← pow_succ']
  have hu : IsUnit ((1-a) * (∑ i ∈ Finset.range d, a^i)) := by
    rw [hc.eq, geom_sum_mul_neg]
    unfold a
    rw [smul_pow]
    exact h.invertible _
  exact (hc.isUnit_mul_iff.mp hu).1

end MathLab.Delay
