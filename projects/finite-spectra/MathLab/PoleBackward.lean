import MathLab.DelayExample
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The left half of a bilateral shift. The powers in the Hilbert space have the same factorial bound as on sequences vanishing at infinity. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay

abbrev Seq := lp (fun _ : ℕ => ℂ) 2
abbrev Pair := WithLp 2 (Seq × Seq)

def unit (j : ℕ) : Seq := lp.single 2 j 1

@[simp] theorem unit_self (j : ℕ) : unit j j = 1 := lp.single_apply_self _ _ _
theorem unit_ne {i j : ℕ} (h : i ≠ j) : unit j i = 0 := lp.single_apply_ne _ _ _ h

theorem two_pos : (0:ℝ) < (2:ENNReal).toReal := by norm_num

theorem bound_shift (x y : Seq) (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ i, ‖y i‖ ≤ c * ‖x (i+k)‖) : ‖y‖ ≤ c * ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le two_pos (by positivity)
  intro s
  apply le_trans (Finset.sum_le_sum (s:=s)
    (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (hl i) two_pos.le))
  simp_rw [Real.mul_rpow hc (norm_nonneg _)]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := lp.sum_rpow_le_norm_rpow two_pos x (s.image (fun i => i+k))
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)] at he
  exact he

def leftMove (x : Seq) : Seq := by
  refine ⟨fun i => weight 1 1 i * x (i+1), memℓp_gen ?_⟩
  have hh := (lp.hasSum_norm two_pos x).summable.comp_injective
    (i:=fun i => i+1) (fun _ _ h => Nat.add_right_cancel h)
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ hh
  intro i
  simp only [Function.comp_apply, norm_mul]
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (weight_bound 1 1 i)) two_pos.le

def left : Seq →L[ℂ] Seq := by
  let f : Seq →ₗ[ℂ] Seq :=
    { toFun := leftMove
      map_add' := fun x y => lp.ext (funext fun i => mul_add _ _ _)
      map_smul' := fun a x => lp.ext (funext fun i => mul_left_comm (weight 1 1 i) a (x (i+1))) }
  refine f.mkContinuous 1 (fun x => bound_shift x _ 1 zero_le_one ?_)
  intro i
  change ‖weight 1 1 i * x (i+1)‖ ≤ _
  rw [norm_mul,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_bound _ _ _)

theorem left_apply (x : Seq) (i : ℕ) : left x i = weight 1 1 i * x (i+1) := rfl

theorem left_power (k : ℕ) (x : Seq) (i : ℕ) :
    (left^k) x i = ↑(heights 1 1 i / heights 1 1 (i+k)) * x (i+k) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_apply_eq_self, add_zero, div_self (heights_pos _ _ i).ne', ofReal_one,
      one_mul]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, left_apply, ih, weight, show i+1+k = i+(k+1) by omega,
      ← mul_assoc, ← ofReal_mul, div_mul_div_cancel₀ (heights_pos _ _ (i+1)).ne']

theorem left_norm (k : ℕ) : ‖left^k‖ ≤ (k.factorial:ℝ)⁻¹ := by
  rw [show (k.factorial:ℝ) = heights 1 1 k by simp [heights]]
  have hk := heights_pos 1 1 k
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply bound_shift x _ k (by positivity)
  intro i
  have hi := heights_pos 1 1 i
  have hn := heights_pos 1 1 (i+k)
  rw [left_power,norm_mul,norm_real,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← one_div,div_le_div_iff₀ hn hk,one_mul]
  exact heights_add 1 1 i k

end MathLab.Pole
