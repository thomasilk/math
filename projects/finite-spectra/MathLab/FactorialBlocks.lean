import MathLab.ResponseJets

/-!
For a fixed length d, all the factors (q+k+1)! with k≤d
can be absorbed into a common exponential times q^q.
-/
noncomputable section
namespace MathLab
open Topology Set Filter
def overhead (d : ℕ) : ℝ := 2 * 4^(d+1)
theorem overhead_pos (d : ℕ) : 0 < overhead d := by unfold overhead; positivity

theorem factorial_block {q d k : ℕ} (hq : d < q) (hk : k ≤ d) :
    ((q+k+1).factorial : ℝ) ≤ (overhead d * q)^q := by
  have hp : 1 ≤ q := by omega
  have ha : (2 : ℝ) ≤ 2^q := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  have hb : (q : ℝ) ≤ 2^q := by exact_mod_cast q.lt_two_pow_self.le
  have hc : (2 : ℝ) * q ≤ 4^q := by
    simpa only [← mul_pow, show (2:ℝ) * 2 = 4 by norm_num] using
      mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
  have he : (↑(q+k+1) : ℝ) ≤ 2 * q := by
    exact_mod_cast (show q + k + 1 ≤ 2 * q by omega)
  calc
    _ ≤ (↑(q+k+1) : ℝ)^(q+k+1) := by exact_mod_cast Nat.factorial_le_pow (q+k+1)
    _ ≤ (2 * q : ℝ)^(q+k+1) := pow_le_pow_left₀ (by positivity) he _
    _ = (2 * q : ℝ)^q * (2 * q : ℝ)^(k+1) := by rw [add_assoc, pow_add]
    _ ≤ (2 * q : ℝ)^q * (4^q : ℝ)^(d+1) := by
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hc _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))) (by positivity)
    _ = _ := by
      unfold overhead
      rw [← pow_mul, mul_comm q, pow_mul, ← mul_pow]
      ring

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T : H →L[ℂ] H}

theorem op_power_bound {C : ℝ} (hC : 1 ≤ C) (ht : ‖T‖ ≤ C) (k : ℕ) :
    ‖T^k‖ ≤ C^k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih ht (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hC) _))

variable [CompleteSpace H]

theorem Quasi.bound_jet (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ)
    {q d k : ℕ} (hq : d < q) (hk : k ≤ d) :
    ‖iteratedDeriv (q+1+k) (fun z => response T φ x z - c) 0‖ ≤
      (overhead d * q)^q * (‖φ‖ * (‖T^q‖ * max 1 ‖T‖ ^ d * ‖x‖)) := by
  rw [show q+1+k = q+k+1 by omega, h.response_jet, norm_mul, Complex.norm_natCast]
  apply mul_le_mul (factorial_block hq hk) _ (norm_nonneg _) (by have := overhead_pos d; positivity)
  refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((T^(q+k)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    (norm_nonneg _))
  rw [pow_add]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (op_power_bound (le_max_left 1 ‖T‖) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hk)

end MathLab
