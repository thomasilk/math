import Questions
import Mathlib.Analysis.SumIntegralComparisons

/-!
Sample the decreasing function u ↦ ψ(x/u) on [1,2].
Both endpoints are included in the integer product.
-/
noncomputable section
namespace LCM
open Chebyshev Real MeasureTheory Questions

def average (x : ℝ) : ℝ := ∫ u in (1:ℝ)..2, psi (x/u)

def deficit (x : ℝ) : ℝ := x * log 2 - average x

theorem anti_profile {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    AntitoneOn (fun u : ℝ => psi (x/u)) (Set.Icc a b) := by
  intro u hu v _ huv
  exact psi_mono (div_le_div_of_nonneg_left hx (ha.trans_le hu.1) huv)

theorem integrable_profile {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun u : ℝ => psi (x/u)) volume 1 2 := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact anti_profile hx zero_lt_one

theorem average_nonneg (x : ℝ) : 0 ≤ average x :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => psi_nonneg _)

theorem average_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : average x ≤ average y := by
  refine intervalIntegral.integral_mono_on (by norm_num) (integrable_profile hx)
    (integrable_profile (hx.trans hxy)) ?_
  intro u hu
  exact psi_mono (div_le_div_of_nonneg_right hxy (zero_le_one.trans hu.1))

theorem average_measurable : Measurable average := by
  have monotone : Monotone average := by
    intro x y h
    rcases le_total 0 x with hx|hx
    · exact average_mono hx h
    have hz : average x = 0 := by
      unfold average
      calc
        _ = ∫ _ in (1:ℝ)..2, (0:ℝ) := by
          refine intervalIntegral.integral_congr ?_
          rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
          intro u hu
          exact psi_eq_zero_of_le_one
            ((div_nonpos_of_nonpos_of_nonneg hx (zero_le_one.trans hu.1)).trans zero_le_one)
        _ = 0 := by simp
    rw [hz]
    exact average_nonneg y
  exact monotone.measurable

open Finset

theorem product_pos (n : ℕ) : 0 < product n :=
  Finset.prod_pos fun _ _ => Nat.lcmUpto_pos _

theorem log_product (n : ℕ) :
    log (product n) = ∑ j ∈ Icc n (2*n), psi ((n:ℝ)^3 / (j:ℝ)) := by
  unfold product
  rw [Nat.cast_prod, Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _))]
  refine sum_congr rfl fun j _ => ?_
  rw [psi_eq_psi_coe_floor, Nat.floor_div_natCast, ← Nat.cast_pow, Nat.floor_natCast,
    psi_eq_log_lcmUpto]

theorem greater_iff (n : ℕ) : Greater n ↔ (n:ℝ)^3 * log 2 < log (product n) := by
  have h : (0:ℝ) < product n := by exact_mod_cast product_pos n
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
  rw [show (n:ℝ)^3 = ((n^3:ℕ):ℝ) by simp, ← Real.log_pow,
    Real.log_lt_log_iff (by positivity) h]
  exact_mod_cast (Iff.rfl : 2 ^ (n ^ 3) < product n ↔ _)

theorem integral_profile {n : ℕ} (hn : 0 < n) :
    (∫ u in (n:ℝ)..↑(2*n : ℕ), psi ((n:ℝ)^3/u)) = n * average ((n:ℝ)^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let f (u : ℝ) := psi ((n:ℝ)^2/u)
  have he : (fun u : ℝ => psi ((n:ℝ)^3/u)) = fun u => f (u/n) := by
    funext u
    unfold f
    rw [div_div_eq_mul_div, pow_succ]
  rw [he, intervalIntegral.integral_comp_div f hn'.ne', div_self hn'.ne']
  have hu : ((2*n : ℕ):ℝ)/n = 2 := by push_cast; field_simp
  rw [hu, smul_eq_mul]
  rfl

theorem boxes {n : ℕ} (hn : 0 < n) :
    n * average ((n:ℝ)^2) + psi ((n:ℝ)^2/2) ≤ log (product n) ∧
    log (product n) ≤ n * average ((n:ℝ)^2) + psi ((n:ℝ)^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let f (u : ℝ) := psi ((n:ℝ)^3/u)
  let F (i : ℕ) := f i
  have hle : n ≤ 2*n := by omega
  have ha : AntitoneOn f (Set.Icc (n:ℝ) ↑(2*n:ℕ)) := anti_profile (by positivity) hn'
  have low := ha.integral_le_sum_Ico hle
  have high := ha.sum_le_integral_Ico hle
  have eqsum : log (product n) = ∑ i ∈ Ico n (2*n), F i + F (2*n) := by
    rw [sum_Ico_add_eq_sum_Icc hle]
    exact log_product n
  have hright : F (2*n) = psi ((n:ℝ)^2 / 2) := by
    unfold F f
    congr 1
    push_cast
    field_simp
  have hleft : F n = psi ((n:ℝ)^2) := by
    unfold F f
    congr 1
    field_simp
  have heq : (∫ x in (n:ℝ)..↑(2*n:ℕ), f x) = n * average ((n:ℝ)^2) :=
    integral_profile hn
  rw [heq] at low high
  rw [eqsum, ← hright, ← hleft]
  refine ⟨add_le_add_left low _, ?_⟩
  have hsub := sum_Ico_sub F hle
  rw [sum_sub_distrib] at hsub
  change (∑ i ∈ Ico n (2*n), F (i+1)) ≤ n * average ((n:ℝ)^2) at high
  linarith

end LCM

