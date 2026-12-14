import MathLab.FactorialBlocks
import MathLab.RateLimit
import MathLab.SharpFactorial

/-!
Sharp loss in the allowable exponential slope for a finite lower limit.
-/
noncomputable section
namespace MathLab
open Topology Set Filter
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

theorem Quasi.sharp_jet (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ)
    {q d k : ℕ} (hq : d < q) (hk : k ≤ d) :
    ‖iteratedDeriv (q+1+k) (fun z => response T φ x z - c) 0‖ ≤
      Real.exp 1 * 2^(d+2) * q^(d+2) * ((q:ℝ) / Real.exp 1)^q *
      (‖φ‖ * (‖T^q‖ * max 1 ‖T‖ ^ d * ‖x‖)) := by
  rw [show q+1+k = q+k+1 by omega, h.response_jet, norm_mul, Complex.norm_natCast]
  apply mul_le_mul (factorial_window hq hk) _ (norm_nonneg _) (by positivity)
  refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((T^(q+k)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    (norm_nonneg _))
  rw [pow_add]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (op_power_bound (le_max_left 1 ‖T‖) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hk)

theorem lowerRate.scaled (h : lowerRate T ≠ ⊤)
    (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ) {B : ℝ} (hB : 0 < B)
    (hsmall : B * (lowerRate T).toReal < Real.exp 1) :
    SmallAt (fun z => response T φ x z - c) B := by
  intro A hA d
  let L : ℝ := A * B * ‖φ‖ * ‖x‖ * max 1 ‖T‖ ^ d * Real.exp 1 * 2^(d+2)
  have hl : 0 ≤ L := by unfold L; positivity
  obtain ⟨r, hr, hr'⟩ := exists_between ((lt_div_iff₀' hB).mpr hsmall)
  have hr0 := ENNReal.toReal_nonneg.trans hr.le
  have hr1 : B * r / Real.exp 1 < 1 :=
    (div_lt_one (by positivity)).mpr ((lt_div_iff₀' hB).mp hr')
  have hf := poly_times_small (by positivity) hr1 L (d+2)
  obtain ⟨q, ⟨hq, hu⟩, hb⟩ := lowerRate.pick h hr ((eventually_gt_atTop d).and hf)
  have hqp : 0 < q := by omega
  have hr2 : B * rate T q / Real.exp 1 ≤ B * r / Real.exp 1 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb.le hB.le) (by positivity)
  refine ⟨q+1, fun k hk => ?_⟩
  have hj := (lowerRate.finite_quasi h).sharp_jet φ x c hq hk
  apply (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ A * B^(q+1))).trans_lt
  calc
    _ = L * (q:ℝ)^(d+2) * (B * rate T q / Real.exp 1)^q := by
      unfold L
      rw [div_pow, div_pow, mul_pow B (rate T q), ← power_rate T hqp, pow_succ]
      ring
    _ ≤ L * (q:ℝ)^(d+2) * (B * r / Real.exp 1)^q := by
      have := rate_nonneg T q
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr2 _) (by positivity)
    _ < 1 := hu

end MathLab
