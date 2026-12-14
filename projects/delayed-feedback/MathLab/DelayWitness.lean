import MathLab.DelaySmaller
import MathLab.DelayUnbounded
import MathLab.DelayTruncate
import MathLab.DelayCriterion

/-! The new zero condition really can hold when the earlier one fails maximally. The perturbation itself has a direct coordinate formula. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem killed (m p : ℕ) : shift m p (spike 0) = 0 := by
  ext i
  rw [shift_apply, spike_apply, ite_eq_right (by omega), mul_zero]
  rfl

theorem spike_ne (k : ℕ) : spike k ≠ 0 := by
  intro h
  have he : spike k k = 0 := DFunLike.congr_fun h k
  simp [spike_apply] at he

def second := observe.comp (shift 3 2)

theorem second_reading (x : Seqs) : second x = x 1 := by
  change shift 3 2 x 0 = _
  rw [shift_apply]
  norm_num [weight,heights]

theorem second_ne : second ≠ 0 := by
  intro h
  have he : second (spike 1) = 0 := DFunLike.congr_fun h (spike 1)
  simp [second_reading, spike_apply] at he

def perturb := second.smulRight (spike 0)

theorem compare :
    lowerRate (shift 3 2) = ⊤ ∧ lowerRate (shift 3 2 ^ 2) = 0 ∧
    Quasi (shift 3 2) ∧ Module.rank ℂ (LinearMap.range perturb.toLinearMap) = 1 ∧
    perturb^2 = 0 ∧ Quasi (shift 3 2+perturb) := by
  have hu : lowerRate (shift 3 2) = ⊤ := by
    simpa only [pow_one] using unbounded_rate (m:=3) (p:=2) (k:=1) (by decide) (by decide)
  have he : lowerRate (shift 3 2 ^ 2) = 0 := small_rate (by decide) (by decide)
  have ht := quasi_of_pow (lowerRate.quasi he)
  have hn : ∀ n : ℕ, second ((shift 3 2 ^ n) (spike 0)) = 0 := by
    intro n
    cases n with
    | zero => rw [pow_zero, one_apply_eq_self, second_reading, spike_apply, ite_eq_right (by decide)]
    | succ k => rw [pow_succ, mul_apply_eq_comp, killed, map_zero, map_zero]
  refine ⟨hu,he,ht,rank_one (spike_ne 0) second_ne,?_,ht.add_of_zero ?_⟩
  · have hh := (vanish_iff (spike_ne 0) second_ne (shift 3 2) 0).mpr (hn 0)
    rwa [pow_zero,mul_one,← pow_two] at hh
  · intro z
    rw [response, silent ht hn, mul_zero]

end MathLab.Delay
