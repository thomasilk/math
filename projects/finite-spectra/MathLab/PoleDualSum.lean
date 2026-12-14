import MathLab.PoleDual

/-! For a continuous linear functional on c₀, its coordinate coefficients are absolutely summable. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

def signOf (z : ℂ) : ℂ := ↑‖z‖ / z

theorem sign_bound (z : ℂ) : ‖signOf z‖ ≤ 1 := by
  rw [signOf,norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

theorem sign_mul (z : ℂ) : signOf z * z = ↑‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

theorem coord_bound (v : Dual) (s : Finset ℕ) : ∑ i ∈ s, ‖v (spike i)‖ ≤ ‖v‖ := by
  let c (i : ℕ) := signOf (v (spike i))
  let p := ∑ i ∈ s, c i • spike i
  have hp : ‖p‖ ≤ 1 := by
    apply sup_bound zero_le_one
    intro j
    change ‖point j p‖ ≤ 1
    unfold p
    rw [map_sum]
    simp only [map_smul,point_apply,smul_eq_mul,spike_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq]
    split
    · exact sign_bound _
    · simp
  have h : v p = ↑(∑ i ∈ s, ‖v (spike i)‖) := by
    unfold p c
    simp only [map_sum,map_smul,smul_eq_mul,sign_mul,ofReal_sum]
  have hu := (v.le_opNorm p).trans (mul_le_of_le_one_right (norm_nonneg _) hp)
  rwa [h,norm_real,Real.norm_of_nonneg (by positivity)] at hu

theorem dual_summable (v : Dual) : Summable (fun i : ℕ => v (spike i) • point i) := by
  have ht : Summable (fun i : ℕ => ‖v (spike i)‖) :=
    summable_of_sum_le (fun i => norm_nonneg _) (coord_bound v)
  apply Summable.of_norm_bounded ht
  intro i
  rw [norm_smul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound (point i) zero_le_one
  intro x
  rw [one_mul]
  exact pointwise x i

end MathLab.Pole
