import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
Arbitrarily small powers along one subsequence suffice for quasinilpotence.
The existence of a limit for the full sequence is the important input.
-/
noncomputable section
namespace MathLab
open Filter Topology

/-- A concrete rate along any increasing sequence of positive exponents. -/
theorem fast_root_limit {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (T : A) (q : ℕ → ℕ) (hq : StrictMono q) (hp : ∀ n, 0 < q n)
    (hd : ∀ n : ℕ, ‖T ^ (q n)‖ ≤ (1 / ((n : ℝ) + 1)) ^ (q n)) :
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ => ‖T ^ (q n)‖ ^ (1 / (q n : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => ?_) (fun n => ?_)
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · change ‖T ^ (q n)‖ ^ (1 / (q n : ℝ)) ≤ 1 / ((n : ℝ) + 1)
      refine (Real.rpow_le_rpow (norm_nonneg _) (hd n) (by positivity)).trans ?_
      rw [one_div (q n : ℝ), Real.pow_rpow_inv_natCast (by positivity) (hp n).ne']
  have hf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have he : spectralRadius ℂ T = 0 := by
    simpa using tendsto_nhds_unique (hf.comp hq.tendsto_atTop) (ENNReal.tendsto_ofReal hc)
  rw [he] at hf
  have hl := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hl

end MathLab
