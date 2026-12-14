import MathLab.PrimeGrid
import Mathlib.Algebra.BigOperators.Intervals

/-!
An extremal example for the grid estimate. Put point masses at the fourth
powers so that the graph before subtracting log is precisely its piecewise
linear interpolant in reciprocal coordinates. The masses are differences
of consecutive secant slopes.
-/
noncomputable section
namespace MathLab.Grid.Example
open Real Finset

def secant (x y : ℝ) : ℝ := (log y - log x) / (1 / x - 1 / y)

theorem secant_bounds {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x ≤ secant x y ∧ secant x y ≤ y := by
  have hy := hx.trans hxy
  have hp := sub_pos.mpr (one_div_lt_one_div_of_lt hx hxy)
  have hlo := one_sub_inv_le_log_of_pos (div_pos hy hx)
  have hhi := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at hlo hhi
  unfold secant
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · convert hlo using 1
    field_simp
  · convert hhi using 1
    field_simp

def slope (n : ℕ) : ℝ := if n = 0 then 0 else
  secant ((n : ℝ) ^ 4) ((n + 1 : ℝ) ^ 4)

theorem slope_bounds (n : ℕ) :
    (n : ℝ) ^ 4 ≤ slope n ∧ slope n ≤ (n + 1 : ℝ) ^ 4 := by
  by_cases hn : n = 0
  · simp [hn, slope]
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [slope, ite_eq_right hn]
  exact secant_bounds (by positivity) (by gcongr; linarith)

theorem slope_mono : Monotone slope := by
  refine monotone_nat_of_le_succ fun n => (slope_bounds n).2.trans ?_
  simpa only [Nat.cast_add, Nat.cast_one] using (slope_bounds (n + 1)).1

def jump (n : ℕ) : ℝ := slope n - slope (n - 1)

def mass : ℕ → ℝ := Function.extend (fun k : ℕ => k ^ 4) jump (fun _ => 0)

theorem fourth_strict : StrictMono fun k : ℕ => k ^ 4 :=
  fun _ _ h => pow_lt_pow_left₀ h (Nat.zero_le _) (by decide)

theorem at_fourth (n : ℕ) : mass (n ^ 4) = jump n :=
  fourth_strict.injective.extend_apply jump (fun _ => 0) n

theorem support {m : ℕ} (hm : mass m ≠ 0) : ∃ k : ℕ, k ^ 4 = m := by
  by_contra h
  exact hm (Function.extend_apply' jump (fun _ => 0) m h)

theorem nonneg (m : ℕ) : 0 ≤ mass m := by
  by_cases h : mass m = 0
  · exact h.ge
  obtain ⟨k, rfl⟩ := support h
  rw [at_fourth, jump]
  exact sub_nonneg.mpr (slope_mono (Nat.sub_le _ _))

theorem telescope (n : ℕ) : ∑ k ∈ Icc 1 n, jump k = slope n := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n) jump, ih, jump, Nat.add_sub_cancel]
    ring

theorem mass_sum (n : ℕ) : ∑ m ∈ Icc 1 (n ^ 4), mass m = slope n := by
  have hsub : (Icc 1 n).image (fun k : ℕ => k ^ 4) ⊆ Icc 1 (n ^ 4) := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨one_le_pow₀ hk₁, fourth_strict.monotone hk₂⟩
  rw [← sum_subset hsub, sum_image fourth_strict.injective.injOn]
  · simp_rw [at_fourth]
    exact telescope n
  · intro m hm h
    by_contra hne
    obtain ⟨k, rfl⟩ := support hne
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hm
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; norm_num at hk₁)
    exact h (mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, fourth_strict.le_iff_le.mp hk₂⟩, rfl⟩)

def ramp (z : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊z⌋₊, mass m * (1 / (m : ℝ) - 1 / z)⁺

def residual (z : ℝ) : ℝ := ramp z - log z

theorem weighted : Weighted residual 1 := by
  refine ⟨mass, 0, nonneg, fun A z hz hA => ?_⟩
  rw [residual, ramp, one_mul, sub_zero]
  congr 1
  refine sum_subset (Icc_subset_Icc_right hA) fun m hm h => ?_
  have h₁ := (mem_Icc.mp hm).1
  have h₂ : ⌊z⌋₊ < m := lt_of_not_ge (fun h₂ => h (mem_Icc.mpr ⟨h₁, h₂⟩))
  have hl := (Nat.floor_lt hz.le).mp h₂
  rw [posPart_def, sup_eq_right.mpr (sub_nonpos.mpr (one_div_le_one_div_of_le hz hl.le)),
    mul_zero]

end MathLab.Grid.Example
