import MathLab.Resolvent
import MathLab.SlowEntire

/-!
Select only a sparse sequence of powers. The inverse of I - zT is
bounded by a finite geometric sum on each corresponding disk.
-/
noncomputable section
namespace MathLab
open Topology Set Filter Polynomial

def radius (q : ℕ) : ℝ := ((q : ℝ) + 1)^3
def tiny (q : ℕ) : ℝ := 1 / (2 * radius q ^ q)

theorem one_le_radius (q : ℕ) : 1 ≤ radius q :=
  one_le_pow₀ (by simp)

theorem tiny_pos (q : ℕ) : 0 < tiny q := by unfold tiny radius; positivity

theorem cube_bound (q : ℕ) :
    radius q ^ (q+1) ≤ Real.exp (3 * ((q : ℝ)+1)^2) := by
  calc
    _ ≤ (Real.exp (q : ℝ) ^ 3) ^ (q+1) :=
      pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) _
    _ = Real.exp ((↑(q+1 : ℕ) : ℝ) * (3 * (q : ℝ))) := by
      rw [Real.exp_nat_mul, show (3 : ℝ) = (↑(3:ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q])

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

theorem Quasi.bound_U (h : Quasi T) (ht : ‖T‖ ≤ 1) {q : ℕ} (htq : ‖T ^ q‖ ≤ tiny q)
    (z : ℂ) (hz : ‖z‖ ≤ radius q) : ‖U T z‖ ≤ 2*q * radius q ^ q := by
  let a := z • T
  have hr := one_le_radius q
  have hr0 : 0 < radius q := by linarith
  have hp : ‖a ^ q‖ ≤ 1/2 := by
    unfold a
    rw [smul_pow, norm_smul, Complex.norm_pow]
    calc
      _ ≤ radius q ^ q * tiny q :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) htq (norm_nonneg _) (by positivity)
      _ = 1/2 := by unfold tiny; field_simp
  have hu : (1 - a) * U T z = 1 := h.U_left z
  have he : U T z - a ^ q * U T z = ∑ i ∈ Finset.range q, a ^ i := by
    calc
      _ = (1 - a ^ q) * U T z := by rw [sub_mul, one_mul]
      _ = (∑ i ∈ Finset.range q, a ^ i) * (1-a) * U T z := by rw [geom_sum_mul_neg]
      _ = _ := by rw [mul_assoc, hu, mul_one]
  have ha (i : ℕ) : ‖a ^ i‖ ≤ radius q ^ i := by
    induction i with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ i ih =>
      have hA : ‖a‖ ≤ radius q := by
        unfold a
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans hz
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hA (norm_nonneg _) (by positivity))
  have hs : ‖∑ i ∈ Finset.range q, a ^ i‖ ≤ (q : ℝ) * radius q ^ q := by
    refine (norm_sum_le _ _).trans ?_
    have hb := Finset.sum_le_card_nsmul (Finset.range q) (fun i => ‖a ^ i‖) (radius q ^ q)
      (fun i hi => (ha i).trans (pow_le_pow_right₀ hr (Finset.mem_range.mp hi).le))
    simpa only [Finset.card_range, nsmul_eq_mul] using hb
  have hg := norm_sub_norm_le (U T z) (a^q * U T z)
  rw [he] at hg
  have hi := (norm_mul_le (a ^ q) (U T z)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  linarith

theorem Quasi.bound_response (h : Quasi T) (ht : ‖T‖ ≤ 1) {q : ℕ}
    (htq : ‖T ^ q‖ ≤ tiny q) (φ : H →L[ℂ] ℂ) (x : H) (c z : ℂ) (hz : ‖z‖ ≤ radius q) :
    ‖response T φ x z - c‖ ≤
      (2 * ‖φ‖ * ‖x‖ + ‖c‖) * ((q : ℝ) + 1) * radius q ^ (q+1) := by
  have hr := one_le_radius q
  have hr0 := zero_le_one.trans hr
  have ha : ‖response T φ x z‖ ≤ (2 * ‖φ‖ * ‖x‖) * (q : ℝ) * radius q ^ (q+1) := by
    unfold response entry
    rw [norm_mul, pow_succ]
    calc
      _ ≤ radius q * (‖φ‖ * (2*q * radius q ^ q * ‖x‖)) :=
        mul_le_mul hz ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (((U T z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (h.bound_U ht htq z hz) (norm_nonneg _)))
          (norm_nonneg _))) (norm_nonneg _) hr0
      _ = _ := by ring
  have hb : ‖c‖ ≤ ‖c‖ * radius q ^ (q+1) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr)
  have hc : 0 ≤ (2 * ‖φ‖ * ‖x‖ + ‖c‖ * q) * radius q ^ (q+1) := by positivity
  linarith [norm_sub_le (response T φ x z) c]


/-- The extra cubic power in the radius gives a simple growth estimate. -/
theorem Quasi.slow_response (h : Quasi T) (ht : ‖T‖ ≤ 1) {q : ℕ → ℕ}
    (hq : StrictMono q) (hb : ∀ n, ‖T ^ (q n)‖ ≤ tiny (q n))
    (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ) : Slow (fun z => response T φ x z - c) := by
  intro ε hε A hA L
  let D := A * (2 * ‖φ‖ * ‖x‖ + ‖c‖)
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max L ((D+3)/ε))
  have hl := lt_of_le_of_lt (le_max_left _ _) hN
  have hqN : (N : ℝ) ≤ q N := by exact_mod_cast hq.id_le N
  let r : ℝ := (q N : ℝ) + 1
  have hr : 1 ≤ r := by unfold r; simp
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hk : D + 3 ≤ r * ε := by
    have := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hN)
    exact this.le.trans (mul_le_mul_of_nonneg_right (by unfold r; linarith) hε.le)
  have hr3 : r ≤ radius (q N) := by
    change r ≤ r^3
    simpa using pow_le_pow_right₀ hr (show 1 ≤ 3 by decide)
  refine ⟨radius (q N), lt_of_lt_of_le (by unfold r; linarith) hr3, fun z hz => ?_⟩
  have hy := mul_le_mul_of_nonneg_left (h.bound_response ht (hb N) φ x c z hz.le) hA.le
  have hp : D * r + 3 * r^2 ≤ ε * radius (q N) := by
    change D * r + 3 * r^2 ≤ ε * r^3
    calc
      _ ≤ (D + 3) * r^2 := by nlinarith [mul_nonneg hd (show 0 ≤ r^2-r by nlinarith)]
      _ ≤ (r * ε) * r^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ D * r * radius (q N) ^ (q N+1) := by
      unfold D r
      simpa only [mul_assoc] using hy
    _ ≤ Real.exp (D * r) * Real.exp (3 * r^2) := by
      apply mul_le_mul _ (cube_bound (q N)) (by have := one_le_radius (q N); positivity)
        (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (D*r)]
    _ ≤ Real.exp (ε * radius (q N)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hp

/-- Each complex value is taken infinitely many times. -/
theorem Quasi.all_values (h : Quasi T) (ht : ‖T‖ ≤ 1) {q : ℕ → ℕ}
    (hq : StrictMono q) (hb : ∀ n, ‖T ^ (q n)‖ ≤ tiny (q n))
    (hm : NoMiddle T) (hi : ¬FiniteDimensional ℂ H)
    {φ : H →L[ℂ] ℂ} {x : H} (hx : x ≠ 0) (hφ : φ ≠ 0) (c : ℂ) :
    {z | response T φ x z = c}.Infinite := by
  have hu := h.slow_response ht hq hb φ x c
  have hd := (h.response_diff φ x).sub (differentiable_const c)
  have hp : ¬∃ P : ℂ[X], ∀ z, response T φ x z - c = P.eval z := by
    rintro ⟨P, hP⟩
    exact h.response_not_polynomial hm hi hx hφ (P + C c)
      (fun z => by rw [eval_add, eval_C, ← hP z, sub_add_cancel])
  simpa only [sub_eq_zero] using hu.infinite_zeros hd hp

end MathLab
