import MathLab.WaveSum
import Mathlib.Algebra.Order.Floor.Ring

/-!
Sample locations chosen from a set of real scales. Each large x admits a
sample y just to its right, with log gap at most K x^(-η). The samples need
not be regular or integral. Every fixed positive integral power is covered.
-/
noncomputable section
namespace MathLab.Sampling
open Real Filter

def Covers (S : Set ℝ) (η K : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ y ∈ S, x ≤ y ∧ log y - log x ≤ K * x ^ (-η)

def UpperOn (R : ℝ → ℝ) (S : Set ℝ) (β : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x : ℝ in atTop, x ∈ S → R x ≤ A * x ^ (β - 1)

def Upper (R : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x : ℝ in atTop, R x ≤ A * x ^ (β - 1)

def Approx (R : ℝ → ℝ) (p c : ℕ → ℂ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧
    ∀ᶠ x : ℝ in atTop, |R x - signal p c x| ≤ E * x ^ ((1 : ℝ) / 2 - 1)

def powerSet (d : ℕ) : Set ℝ := Set.range fun n : ℕ => (n : ℝ) ^ d

theorem powers_cover {d : ℕ} (hd : 0 < d) :
    Covers (powerSet d) ((d : ℝ)⁻¹) (d : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  let t := x ^ (d : ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have htd : t ^ d = x := rpow_inv_natCast_pow hx.le hd.ne'
  let n := ⌊t⌋₊ + 1
  have hl : t < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one t
  have hr : (n : ℝ) ≤ t + 1 := by simpa [n] using Nat.floor_le ht.le
  have hnp := ht.trans hl
  refine ⟨_, ⟨n, rfl⟩, htd.symm.le.trans (pow_le_pow_left₀ ht.le hl.le d), ?_⟩
  have hu : log (n / t) ≤ t⁻¹ := by
    refine (log_le_sub_one_of_pos (div_pos hnp ht)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ ht, add_mul, inv_mul_cancel₀ ht.ne', one_mul]
    linarith
  have he : log x = d * log t := by rw [← log_pow, htd]
  rw [log_div hnp.ne' ht.ne'] at hu
  rw [log_pow, he, ← mul_sub, rpow_neg hx.le]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

theorem powers_upper_iff {R : ℝ → ℝ} {β : ℝ} {d : ℕ} (hd : 0 < d) :
    UpperOn R (powerSet d) β ↔
      ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, R ((n : ℝ) ^ d) ≤ A * ((n : ℝ) ^ d) ^ (β - 1) := by
  constructor
  · rintro ⟨A, hA, hs⟩
    obtain ⟨X, hX⟩ := eventually_atTop.1 hs
    obtain ⟨N, hN⟩ := exists_nat_ge (max 1 X)
    refine ⟨A, hA, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp
      (hN.trans (show (N : ℝ) ≤ n by exact_mod_cast hn))
    exact hX _ (h₂.trans (le_self_pow₀ h₁ hd.ne')) ⟨n, rfl⟩
  · rintro ⟨A, hA, hs⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    refine ⟨A, hA, ?_⟩
    filter_upwards [eventually_ge_atTop ((N : ℝ) ^ d)] with z hz
    rintro ⟨n, rfl⟩
    exact hN n (by exact_mod_cast (pow_le_pow_iff_left₀
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd.ne').mp hz)

end MathLab.Sampling
