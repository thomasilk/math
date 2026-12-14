import MathLab.DelayDisks
import MathLab.DelayReduction

/-! The exponent and sharp size restriction are determined by the first measurement that is allowed to be nonzero. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

open Polynomial

theorem normal (h : lowerRate (T^(d+1)) ≠ ⊤)
    (hz : ∀ j < d, φ ((T^j) x) = 0) (hp : Quasi (T+φ.smulRight x)) :
    (∀ z : ℂ, response T φ x z = 1 - exp (-φ ((T^d) x)*z^(d+1))) ∧
    Real.exp 1 * ‖φ ((T^d) x)‖ ≤ (lowerRate (T^(d+1))).toReal := by
  have ht := lowerRate.finite_quasi h
  have hq := quasi_of_pow ht
  have hs := one_term hq hp (on_disks (Nat.succ_pos d) h φ x) hz
  have hu := reduce (f := fun z => 1-exp (-φ ((T^d) x)*z)) hq ht hs
  have ha := lowerRate.slope h φ ((T^d) x) 1
    (show (-1:ℂ[X]) ≠ 0 by simp) (a := -φ ((T^d) x)) (by
      intro z
      rw [hu]
      simp)
  exact ⟨hs, by simpa only [norm_neg] using ha⟩

theorem all_zero (h : lowerRate (T^(d+1)) = 0)
    (hz : ∀ j < d, φ ((T^j) x) = 0) (hp : Quasi (T+φ.smulRight x)) :
    ∀ z : ℂ, response T φ x z = 0 := by
  obtain ⟨hs, he⟩ := normal (ne_of_eq_of_ne h ENNReal.zero_ne_top) hz hp
  rw [h, ENNReal.toReal_zero] at he
  have hv : φ ((T^d) x) = 0 := by
    by_contra hn
    exact (mul_pos (Real.exp_pos 1) (norm_pos_iff.mpr hn)).not_ge he
  intro z
  rw [hs, hv, neg_zero, zero_mul, exp_zero, sub_self]

theorem power_has_middle (hd : 0 < d) (h : lowerRate (T^(d+1)) ≠ ⊤)
    (hx : x ≠ 0) (hf : φ ≠ 0) (hz : ∀ j < d, φ ((T^j) x) = 0)
    (hp : Quasi (T+φ.smulRight x)) : ¬ NoMiddle (T^(d+1)) := by
  intro hm
  obtain ⟨k,hk⟩ := hm.detect hx hf
  have hu := early_zero (f := fun z => 1-exp (-φ ((T^d) x)*z))
    (quasi_of_pow (lowerRate.finite_quasi h)) (normal h hz hp).1 hd k
  rw [pow_zero, one_apply_eq_self] at hu
  exact hk hu

end MathLab.Delay
