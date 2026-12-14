import MathLab.DelayStability
import MathLab.DelaySequence
import MathLab.DelayExample

/-! Equality at every delay. The only amplitudes with spectral radius zero are zero and one. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem feed_ne (d : ℕ) : feed d ≠ 0 := by
  intro he
  have hh : feed d d = 0 := DFunLike.congr_fun he d
  exact one_ne_zero ((feed_first d).symm.trans hh)

theorem rate_finite (d : ℕ) : lowerRate (device d ^(d+1)) ≠ ⊤ :=
  (lt_of_le_of_lt (rate_upper d) ENNReal.ofReal_lt_top).ne

theorem device_quasi (d : ℕ) : Quasi (device d) :=
  quasi_of_pow (lowerRate.finite_quasi (rate_finite d))

theorem exact_response (d : ℕ) (z : ℂ) :
    response (device d) observe (feed d) z = 1 - exp (-(1:ℂ)*z^(d+1)) := by
  have hm := lowerRate.finite_quasi (rate_finite d)
  have he := sequence hm (measure_on d)
  rw [response, group_entry (device_quasi d) hm, Finset.sum_eq_single d]
  · rw [← mul_assoc, ← pow_succ', neg_one_mul]
    exact he (z^(d+1))
  · intro j hj hn
    have hu := Finset.mem_range.mp hj
    have ht := silent hm (measure_off d (j:=j) (by omega))
    rw [ht, mul_zero]
  · simp

def injection (d : ℕ) := observe.smulRight (feed d)

theorem injection_rank (d : ℕ) :
    Module.rank ℂ (LinearMap.range (injection d).toLinearMap) = 1 :=
  rank_one (feed_ne d) observe_ne

theorem exact_stability (d : ℕ) :
    Quasi (device d + injection d) ∧ stability (device d) (injection d) = {0,1} := by
  obtain ⟨h,_,hs⟩ := power_exp (device_quasi d) (exact_response d)
  exact ⟨h, hs one_ne_zero⟩

theorem rate_equality (d : ℕ) : lowerRate (device d ^(d+1)) = ENNReal.ofReal (Real.exp 1) := by
  have ht := (normal (rate_finite d) (measured_earlier d) (exact_stability d).1).2
  rw [measured_first, norm_one, mul_one] at ht
  apply le_antisymm (rate_upper d)
  calc
    _ ≤ ENNReal.ofReal (lowerRate (device d ^(d+1))).toReal := ENNReal.ofReal_le_ofReal ht
    _ = _ := ENNReal.ofReal_toReal (rate_finite d)

end MathLab.Delay
