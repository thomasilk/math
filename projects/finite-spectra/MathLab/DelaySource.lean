import MathLab.DelayShift

/-! The sparse input sequence encodes exactly the coefficients of one exponential. It has a nonzero entry only at the end of each block. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

def feed (d : ℕ) : Seqs where
  toFun n := if n % (d+1) = d then (-1:ℂ)^(n/(d+1)) / ((n/(d+1):ℕ)+1:ℂ) else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero d))
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) ht
    simp only [Function.comp_apply]
    split
    · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow,
        ← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]
    · rw [norm_zero]
      positivity

theorem feed_on (d k : ℕ) :
    feed d ((d+1)*k+d) = (-1:ℂ)^k/(k+1:ℂ) := by
  change (if ((d+1)*k+d) % (d+1) = d then _ else _) = _
  simp [Nat.mod_eq_of_lt (show d < d+1 by omega),
    Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt (show d < d+1 by omega)]

theorem feed_off {d j : ℕ} (hj : j < d) (k : ℕ) :
    feed d ((d+1)*k+j) = 0 := by
  change (if ((d+1)*k+j) % (d+1) = d then _ else _) = _
  simp [Nat.mod_eq_of_lt (show j < d+1 by omega), hj.ne]

theorem feed_first (d : ℕ) : feed d d = 1 := by simpa using feed_on d 0

end MathLab.Delay
