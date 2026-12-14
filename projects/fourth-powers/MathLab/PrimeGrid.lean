import MathLab.Reciprocal

/-!
One-sided control from fourth powers. There is no estimate on the
individual weights, no input on short intervals, and no lower bound.
-/
noncomputable section
namespace MathLab.Grid
open Real Filter

/-- All scales at or above the first sample, with no change in the leading
constant and a separate square-root interpolation term. -/
theorem BelowChords.fourth {R : ℝ → ℝ} {α A β : ℝ} {N : ℕ} (hR : BelowChords R α)
    (hα : 0 ≤ α) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hN : 1 ≤ N)
    (hgrid : ∀ n : ℕ, N ≤ n → R ((n : ℝ) ^ 4) ≤ A * ((n : ℝ) ^ 4) ^ (β - 1))
    (z : ℝ) (hz : (N : ℝ) ^ 4 ≤ z) :
    R z ≤ A * z ^ (β - 1) + 2 * α / √z := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hzp := lt_of_lt_of_le (by positivity : 0 < (N : ℝ) ^ 4) hz
  let t := z ^ ((4 : ℕ) : ℝ)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have ht4 : t ^ 4 = z := rpow_inv_natCast_pow hzp.le (by decide)
  let n := ⌊t⌋₊
  have hn' : N ≤ n := Nat.le_floor ((pow_le_pow_iff_left₀ hn.le ht (by decide : 4 ≠ 0)).mp
    (hz.trans_eq ht4.symm))
  have hl : (n : ℝ) ^ 4 ≤ z :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le ht) 4).trans_eq ht4
  have hr : z ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by
    rw [← ht4, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ ht (Nat.lt_floor_add_one t).le 4
  have hpos : (0 : ℝ) < n := hn.trans_le (by exact_mod_cast hn')
  have hlt : (n : ℝ) < ↑(n + 1 : ℕ) := by simp
  have h := hR.cell hα hA hβ hβ' hpos hlt hl hr (hgrid n hn')
    (hgrid (n + 1) (hn'.trans (Nat.le_succ n)))
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_pow, mul_one] using h

/-- A bound only on all sufficiently large fourth powers transfers to
all sufficiently large real arguments. This form directly supplies the
analytic criterion used in the Dirichlet argument. -/
theorem Weighted.eventually_fourth {R : ℝ → ℝ} {α A β : ℝ} (hR : Weighted R α)
    (hα : 0 ≤ α) (hβ : 1 / 2 ≤ β) (hβ' : β ≤ 1)
    (hgrid : ∀ᶠ n : ℕ in atTop, R ((n : ℝ) ^ 4) ≤ A * ((n : ℝ) ^ 4) ^ (β - 1)) :
    ∀ᶠ z : ℝ in atTop, R z ≤ (|A| + 2 * α) * z ^ (β - 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hgrid
  have hs (n : ℕ) (hn : max 1 N ≤ n) :
      R ((n : ℝ) ^ 4) ≤ |A| * ((n : ℝ) ^ 4) ^ (β - 1) :=
    (hN n ((le_max_right _ _).trans hn)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  filter_upwards [eventually_ge_atTop (((max 1 N : ℕ) : ℝ) ^ 4),
      eventually_ge_atTop (1 : ℝ)] with z hz hz'
  have hc := hR.below.fourth hα (abs_nonneg A) (by linarith) hβ'
    (le_max_left 1 N) hs z hz
  refine hc.trans ?_
  rw [add_mul, div_eq_mul_inv, sqrt_eq_rpow, ← rpow_neg (by linarith : 0 ≤ z)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hz' (by linarith)) (by positivity))

end MathLab.Grid
