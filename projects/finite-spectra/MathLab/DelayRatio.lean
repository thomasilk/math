import MathLab.DelayExact

/-! The shifted inputs occupy one residue class. Their nonzero coordinates have decreasing absolute values given by a ratio of two factorials. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

def amount (s k : ℕ) : ℝ := (k.factorial:ℝ) / (k+s+1).factorial

theorem amount_pos (s k : ℕ) : 0 < amount s k := by unfold amount; positivity

theorem amount_succ (s k : ℕ) :
    amount s (k+1) = ((k:ℝ)+1)/(k+s+2:ℝ) * amount s k := by
  rw [amount, amount, Nat.factorial_succ, show k+1+s+1 = (k+s+1)+1 by omega,
    Nat.factorial_succ (k+s+1)]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem amount_anti (s : ℕ) : Antitone (amount s) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [amount_succ]
  apply mul_le_of_le_one_left (amount_pos s k).le
  rw [div_le_one (by positivity)]
  linarith

def track (d t s : ℕ) : Seqs := (device d ^ ((d+1)*s+(d-t))) (feed d)

theorem track_norm {d t : ℕ} (ht : t ≤ d) (s k : ℕ) :
    ‖track d t s ((d+1)*k+t)‖ = amount s k := by
  have he : (d+1)*k+t+((d+1)*s+(d-t)) = (d+1)*(k+s)+d := by rw [mul_add]; omega
  have hm (n : ℕ) {j : ℕ} (hj : j ≤ d) : heights (d+1) 1 ((d+1)*n+j) = n.factorial := by
    rw [heights, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt (by omega : j < d+1),
      add_zero, pow_one]
  rw [track, device, shift_power, he, hm k ht, hm (k+s) le_rfl, feed_on, norm_mul,
    norm_real, Real.norm_of_nonneg (by positivity), norm_div, norm_pow, norm_neg, norm_one,
    one_pow, ← Nat.cast_add_one, norm_natCast, amount, Nat.factorial_succ]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem track_residue {d t i : ℕ} (ht : t ≤ d) (s : ℕ) (hi : track d t s i ≠ 0) :
    i % (d+1) = t := by
  rw [track, device, shift_power] at hi
  have hu := right_ne_zero_of_mul hi
  have hv : (i+((d+1)*s+(d-t))) % (d+1) = d := by
    change (if (i+((d+1)*s+(d-t))) % (d+1) = d then _ else (0:ℂ)) ≠ 0 at hu
    exact of_not_not fun hn => hu (ite_eq_right hn)
  have he : i+((d+1)*s+(d-t)) = (d+1)*(i/(d+1)+s)+(i%(d+1)+(d-t)) := by
    rw [mul_add]
    have := Nat.div_add_mod i (d+1)
    omega
  rw [he, Nat.mul_add_mod] at hv
  have hh : i%(d+1) < d+1 := Nat.mod_lt i (Nat.succ_pos d)
  by_cases hn : i%(d+1) ≤ t
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hl : i%(d+1)+(d-t)-(d+1) < d+1 := by omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hl] at hv
  omega

end MathLab.Delay
