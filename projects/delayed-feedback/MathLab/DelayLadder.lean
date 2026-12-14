import MathLab.DelayRadius

/-! At most one power can have a finite positive lower limit. All higher powers have zero lower limit. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : A}

theorem smaller_rate {m k : ℕ} (hk : m < k)
    (h : lowerRate (T^m) ≠ ⊤) : lowerRate (T^k) = 0 := by
  obtain ⟨q,hq,hl⟩ := lowerRate.finite_subsequence h
  have ht : Quasi T := quasi_of_pow (lowerRate.finite_quasi h)
  have hu : Quasi (T^(k-m)) := by
    have hg : Tendsto (fun n : ℕ => (k-m)*n) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n (by omega)) tendsto_id
    have hz := (ht.comp hg).pow (k-m)
    rw [zero_pow (Nat.sub_pos_of_lt hk).ne'] at hz
    refine hz.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, ← pow_mul, ← Real.rpow_mul_natCast (norm_nonneg _),
      Nat.cast_mul]
    have ha : (0:ℝ) < ↑(k-m:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    congr 1
    field_simp
  have hz := hl.mul (hu.comp hq)
  rw [mul_zero] at hz
  have hv : Tendsto (rate (T^k) ∘ q) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => rate_nonneg _ _) (fun n => ?_) hz
    simp only [Function.comp_apply, rate]
    rw [mul_assoc, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← Nat.add_sub_of_le hk.le, add_mul, pow_add, Nat.add_sub_cancel_left]
    exact norm_mul_le _ _
  have he := (ENNReal.tendsto_ofReal hv).liminf_eq
  rw [ENNReal.ofReal_zero] at he
  change liminf ((fun n : ℕ => ENNReal.ofReal (rate (T^k) n)) ∘ q) atTop = 0 at he
  rw [liminf_comp] at he
  exact le_antisymm ((liminf_le_liminf_of_le hq).trans he.le) bot_le

end MathLab.Delay
