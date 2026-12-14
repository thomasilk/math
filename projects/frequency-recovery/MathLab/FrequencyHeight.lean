import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Between two distinct exponents we can fit an integer sample length.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

open Filter

theorem choose_length {σ κ : ℝ} (hσ : 0 < σ) (h : 1 / σ < κ)
    (C K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ H : ℝ in atTop, ∃ m : ℕ, 0 < m ∧ 2 * C * H < (m : ℝ) ^ σ ∧
      K * H ^ (-κ) * (m : ℝ) ≤ 1 / 2 := by
  obtain ⟨τ, h₁, h₂⟩ := exists_between h
  have ht := lt_trans (one_div_pos.mpr hσ) h₁
  have h₃ : 0 < τ * σ - 1 := sub_pos.mpr ((div_lt_iff₀ hσ).mp h₁)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop h₃).eventually (eventually_gt_atTop (2 * C)),
    (tendsto_rpow_atTop (sub_pos.mpr h₂)).eventually (eventually_gt_atTop (4 * K))]
    with H hH hA hB
  have hp := zero_lt_one.trans_le hH
  let m := ⌈H ^ τ⌉₊
  have hm : (m : ℝ) ≤ 2 * H ^ τ := by
    unfold m
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ H ^ τ), Real.one_le_rpow hH ht.le]
  refine ⟨m, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · change 2 * C < H ^ (τ * σ - 1) at hA
    rw [Real.rpow_sub hp, Real.rpow_one, lt_div_iff₀ hp, Real.rpow_mul hp.le] at hA
    exact hA.trans_le (Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hσ.le)
  · change 4 * K < H ^ (κ - τ) at hB
    rw [Real.rpow_sub hp, lt_div_iff₀ (by positivity)] at hB
    refine le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
    rw [Real.rpow_neg hp.le]
    field_simp
    linarith only [hB]

/-- A fixed scale factor is enough even at the exact exponent. -/
theorem length_at_rate {σ C K : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ H : ℝ, 1 ≤ H → ∃ m : ℕ, 0 < m ∧ 2 * C * H < (m : ℝ) ^ σ ∧
      K * (L * H) ^ (-(1 / σ)) * (m : ℝ) ≤ 1 / 2 := by
  let b := 4 * (1 + K)
  have hb : 1 ≤ b := by unfold b; linarith
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hA : 1 ≤ 2 * C + 1 := by linarith
  refine ⟨b ^ σ * (2 * C + 1), one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hb hσ.le) hA, ?_⟩
  intro H hH
  let M := (2 * C + 1) * H
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA hH
  have hp := zero_lt_one.trans_le hm
  let m := ⌈M ^ (1 / σ)⌉₊
  have ht : (m : ℝ) ≤ 2 * M ^ (1 / σ) := by
    unfold m
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ M ^ (1 / σ)),
      Real.one_le_rpow hm (by positivity : 0 ≤ 1 / σ)]
  refine ⟨m, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · have hlt : 2 * C * H < M := by unfold M; nlinarith
    have hh := Real.rpow_le_rpow (by positivity) (Nat.le_ceil (M ^ (1 / σ))) hσ.le
    rw [← Real.rpow_mul hp.le, div_mul_cancel₀ _ hσ.ne', Real.rpow_one] at hh
    exact hlt.trans_le hh
  · rw [mul_assoc (b ^ σ)]
    change K * (b ^ σ * M) ^ (-(1 / σ)) * (m : ℝ) ≤ _
    rw [Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) hp.le,
      ← Real.rpow_mul hb'.le, mul_one_div_cancel hσ.ne', Real.rpow_one]
    refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
    field_simp
    unfold b
    linarith

end MathLab.Frequencies
