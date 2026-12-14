import MathLab.PoleDual
import MathLab.PoleGrowth

/-! A finite prefix preserves the upper estimate on the lower limit. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

theorem upper_cost (d k : ℕ) :
    lowerRate (forward d k^(d+1)) ≤ ENNReal.ofReal (Real.exp 1) := by
  apply finite_prefix_rate k
  intro n
  rw [←pow_mul]
  apply (forward_norm d k _).trans
  apply (inv_le_inv₀ (length_pos _ _ _) (by positivity)).mpr
  unfold lengthWeight heights
  rw [pow_one]
  have h : n-k ≤ ((d+1)*n-k)/(d+1) := by
    rw [Nat.le_div_iff_mul_le (by positivity),Nat.sub_mul,mul_comm n]
    apply Nat.sub_le_sub_left
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact_mod_cast Nat.factorial_le h

theorem cost_finite (d k : ℕ) : lowerRate (forward d k^(d+1)) ≠ ⊤ :=
  (lt_of_le_of_lt (upper_cost d k) ENNReal.ofReal_lt_top).ne

theorem forward_quasi (d k : ℕ) : Quasi (forward d k) :=
  quasi_of_pow (lowerRate.finite_quasi (cost_finite d k))

end MathLab.Pole
