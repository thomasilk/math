import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Retain the factor e from Stirling's bound. The polynomial in front
does not affect the threshold in a geometric estimate.
-/
noncomputable section
namespace MathLab
open Topology Set Filter
theorem factorial_upper {q : ℕ} (hq : 0 < q) :
    (q.factorial : ℝ) ≤ Real.exp 1 * (2*q) * ((q:ℝ) / Real.exp 1)^q := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ha : Stirling.stirlingSeq q ≤ Stirling.stirlingSeq 1 := by
    obtain _ | q := q
    · omega
    · exact Stirling.stirlingSeq'_antitone (Nat.zero_le q)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at ha
  have hb := (div_le_iff₀ (by positivity)).mp ha
  have hs : Real.sqrt (2*q) ≤ (2*q : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  rw [← mul_assoc] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply mul_le_mul _ hs (by positivity) (by positivity)
  exact div_le_self (by positivity) (Real.one_le_sqrt.mpr (by norm_num))

theorem factorial_extra {q k : ℕ} (h : k ≤ q) :
    ((q+k).factorial : ℝ) ≤ (q.factorial : ℝ) * (2*q)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ]
    push_cast
    have hu : (q:ℝ) + k + 1 ≤ 2*q := by
      exact_mod_cast (show q + k + 1 ≤ 2*q by omega)
    exact (mul_le_mul hu (ih (by omega)) (by positivity) (by positivity)).trans_eq (by ring)

theorem factorial_window {q d k : ℕ} (hq : d < q) (hk : k ≤ d) :
    ((q+k+1).factorial : ℝ) ≤
      Real.exp 1 * 2^(d+2) * q^(d+2) * ((q:ℝ) / Real.exp 1)^q := by
  have hp : 0 < q := by omega
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hp
  rw [add_assoc]
  refine (factorial_extra (by omega : k+1 ≤ q)).trans ?_
  refine (mul_le_mul (factorial_upper hp)
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 2*q by linarith) (by omega : k+1 ≤ d+1))
    (by positivity) (by positivity)).trans_eq ?_
  simp only [mul_pow, pow_succ]
  ring

theorem poly_times_small {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (A : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n:ℝ)^d * b^n < 1 := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d hb hb').const_mul A
  rw [mul_zero] at ht
  simpa only [mul_assoc] using (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))

end MathLab
