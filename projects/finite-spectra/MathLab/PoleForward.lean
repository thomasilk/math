import MathLab.PoleBackward

/-! The forward shift is the Hilbert adjoint. Its k-th range contains every basis vector from position k onward and has zero entries before k. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay ContinuousLinearMap
open scoped InnerProductSpace

def right : Seq →L[ℂ] Seq := adjoint left

theorem adj_pow (k : ℕ) : adjoint (left^k) = right^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,adjoint_one]
  | succ k ih =>
    rw [pow_succ',pow_succ right,← ih]
    exact adjoint_comp left (left^k)

theorem right_norm (k : ℕ) : ‖right^k‖ ≤ (k.factorial:ℝ)⁻¹ := by
  rw [← adj_pow,adjoint.norm_map]
  exact left_norm k

theorem read_unit (x : Seq) (i : ℕ) : ⟪unit i, x⟫_ℂ = x i := by
  rw [unit,lp.inner_single_left,RCLike.inner_apply,map_one,mul_one]

theorem left_unit_eq (i k : ℕ) :
    (left^k) (unit (i+k)) = (↑(heights 1 1 i / heights 1 1 (i+k)) : ℂ) • unit i := by
  apply lp.ext
  funext j
  rw [left_power,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : j = i
  · subst j;rw [unit_self,unit_self]
  rw [unit_ne (by omega : j+k ≠ i+k),unit_ne h,mul_zero,mul_zero]

theorem left_unit_zero {i k : ℕ} (h : i < k) : (left^k) (unit i) = 0 := by
  apply lp.ext
  funext j
  rw [left_power,unit_ne (by omega : j+k ≠ i),mul_zero]
  rfl

theorem right_zero (x : Seq) {i k : ℕ} (h : i < k) : (right^k) x i = 0 := by
  rw [← read_unit,← adj_pow,adjoint_inner_right,left_unit_zero h,inner_zero_left]

theorem right_formula (x : Seq) (i k : ℕ) :
    (right^k) x (i+k) = ↑(heights 1 1 i / heights 1 1 (i+k)) * x i := by
  rw [← read_unit,← adj_pow,adjoint_inner_right,left_unit_eq,inner_smul_left,
    read_unit,Complex.conj_ofReal]

theorem ratio_nonzero (i k : ℕ) : (↑(heights 1 1 i / heights 1 1 (i+k)) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero (heights_pos _ _ _).ne' (heights_pos _ _ _).ne')

theorem right_inj : Function.Injective right := by
  intro u v he
  apply lp.ext
  funext i
  apply mul_left_cancel₀ (ratio_nonzero i 1)
  rw [← right_formula,← right_formula,pow_one,he]

theorem unit_range (i k : ℕ) :
    (∃ w : Seq, (right^k) w = unit i) ↔ k ≤ i := by
  constructor
  · rintro ⟨w,hw⟩
    by_contra! h
    have hh := right_zero w h
    rw [hw,unit_self] at hh
    exact one_ne_zero hh
  intro h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  let c := (↑(heights 1 1 j / heights 1 1 (j+k)) : ℂ)
  refine ⟨c⁻¹ • unit j,lp.ext ?_⟩
  funext m
  rcases lt_or_ge m k with hm | hm
  · rw [right_zero _ hm,unit_ne (by omega : m ≠ k+j)]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm k l,right_formula,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases he : l = j
  · subst l
    rw [add_comm k j,unit_self,unit_self,← mul_assoc,mul_inv_cancel₀ (ratio_nonzero j k),one_mul]
  rw [unit_ne he,unit_ne (by omega : l+k ≠ k+j),mul_zero,mul_zero]

end MathLab.Pole
