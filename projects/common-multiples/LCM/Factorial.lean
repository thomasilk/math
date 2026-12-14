import LCM.Boxes
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Chebyshev's factorial device. Compare the sum of logarithms to its
integral, with the same bound on both sides. The choice of factors and
the convolution identity follow the classical argument, as in the
PNT project, IEANTN/Chebyshev.lean (see SOURCES.md).
-/
noncomputable section
namespace LCM
open Finset Real
open ArithmeticFunction hiding log

def factorialLog (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊x⌋₊, Real.log d

theorem factorial_sum (x : ℝ) :
    factorialLog x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (⌊x⌋₊ / n : ℕ) := by
  unfold factorialLog
  simp_rw [← ArithmeticFunction.log_apply, ← vonMangoldt_mul_zeta]
  exact sum_Ioc_mul_zeta_eq_sum _ _

theorem shift_log {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ Ioc 0 k, log d = ∑ j ∈ Ico 1 k, log (j+1 : ℕ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_top (by omega), ih, sum_Ico_succ_top hk]

theorem factorial_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * log x - x + 1 - log x ≤ factorialLog x ∧
    factorialLog x ≤ x * log x - x + 1 + log x := by
  let k := ⌊x⌋₊
  have hk : 1 ≤ k := Nat.floor_pos.mpr hx
  have ha : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hc : x - k ≤ 1 := by linarith [show x < (k:ℝ) + 1 from Nat.lt_floor_add_one _]
  have hp : (0:ℝ) < k := by linarith
  have hm : MonotoneOn log (Set.Icc (↑(1:ℕ) : ℝ) k) :=
    fun a ha _ _ hab => log_le_log (lt_of_lt_of_le (by norm_num) ha.1) hab
  have hu := hm.sum_le_integral_Ico hk
  have hl := hm.integral_le_sum_Ico hk
  norm_num only [Nat.cast_one] at hu hl
  have hI : (∫ t in (1:ℝ)..x, log t) =
      (∫ t in (1:ℝ)..k, log t) + ∫ t in (k:ℝ)..x, log t := by
    simp only [integral_log]
    ring
  have hf : 0 ≤ ∫ t in (k:ℝ)..x, log t :=
    intervalIntegral.integral_nonneg hb (fun _ ht => log_nonneg (ha.trans ht.1))
  have hg : (∫ t in (k:ℝ)..x, log t) ≤ log x := by
    refine (intervalIntegral.integral_mono_on hb intervalIntegral.intervalIntegrable_log'
      intervalIntegrable_const (fun t ht => log_le_log (hp.trans_le ht.1) ht.2)).trans ?_
    simpa using mul_le_mul_of_nonneg_right hc (log_nonneg hx)
  have hi : (∫ t in (1:ℝ)..x, log t) = x*log x - x + 1 := by simp
  change _ ≤ ∑ d ∈ Ioc 0 k, log d ∧ ∑ d ∈ Ioc 0 k, log d ≤ _
  constructor
  · rw [shift_log hk]
    linarith
  · rw [show Ioc 0 k = Icc 1 k by ext i; simp; omega,
      ← Ico_insert_right hk, sum_insert right_notMem_Ico]
    linarith [log_le_log hp hb]

end LCM

