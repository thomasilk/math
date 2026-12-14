import MathLab.Exceptional

/-! Group the factors of the resolvent into residue classes. Each residue has a separate scalar observation of the d-th power. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem group_U (h : Quasi T) (hp : Quasi (T^d)) (z : ℂ) :
    U T z = U (T^d) (z^d) * (∑ j ∈ Finset.range d, (z • T)^j) := by
  have hu : 1 - z^d • T^d = (∑ j ∈ Finset.range d, (z • T)^j) * (1 - z • T) := by
    rw [geom_sum_mul_neg, smul_pow]
  calc
    _ = U (T^d) (z^d) * (1 - z^d • T^d) * U T z := by rw [hp.U_right, one_mul]
    _ = _ := by rw [hu, ← mul_assoc, mul_assoc _ (1 - z • T), h.U_left, mul_one]

theorem group_entry (h : Quasi T) (hp : Quasi (T^d)) (φ : H →L[ℂ] ℂ) (x : H) (z : ℂ) :
    entry T φ x z =
      ∑ j ∈ Finset.range d, z^j * entry (T^d) φ ((T^j) x) (z^d) := by
  unfold entry
  rw [group_U h hp, mul_apply_eq_comp, sum_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_pow, smul_apply, map_smul, map_smul, smul_eq_mul]

end MathLab.Delay
