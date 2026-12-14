import MathLab.LiminfPower

/-!
Selected-index estimates for a finite lower limit. The limit superior
may be infinite. All real comparisons below assume the lower limit is finite.
-/
noncomputable section
namespace MathLab
open Topology Set Filter
variable {A : Type*} [NormedRing A] {T : A}

theorem lowerRate.finite_subsequence (h : lowerRate T ≠ ⊤) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (rate T ∘ q) atTop (𝓝 (lowerRate T).toReal) := by
  obtain ⟨q, hq, hu⟩ := exists_seq_tendsto_liminf (f := atTop)
    (u := fun q : ℕ => ENNReal.ofReal (rate T q))
  change Tendsto _ _ (𝓝 (lowerRate T)) at hq
  have he := (ENNReal.tendsto_toReal h).comp hq
  refine ⟨q, hu, ?_⟩
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (rate_nonneg T _)] using he

theorem lowerRate.pick (h : lowerRate T ≠ ⊤)
    {r : ℝ} (hr : (lowerRate T).toReal < r) {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
    ∃ q : ℕ, p q ∧ rate T q < r := by
  obtain ⟨q, hq, he⟩ := lowerRate.finite_subsequence h
  obtain ⟨n, pn, hn⟩ := ((hq.eventually hp).and (he.eventually (gt_mem_nhds hr))).exists
  exact ⟨q n, pn, hn⟩

theorem power_rate (T : A) {q : ℕ} (hq : 0 < q) :
    (q : ℝ)^q * ‖T^q‖ = (rate T q)^q := by
  unfold rate
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hq.ne']

theorem lowerRate.disks (h : lowerRate T ≠ ⊤)
    {r : ℝ} (hr : (lowerRate T).toReal < r) {L : ℝ} (hL : 0 < L) (hl : L*r ≤ 1/2)
    {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
    ∃ q : ℕ, p q ∧ (L*q)^q * ‖T^q‖ ≤ 1/2 := by
  obtain ⟨q, ⟨hq, hu⟩, hb⟩ := lowerRate.pick h hr ((eventually_gt_atTop 0).and hp)
  refine ⟨q, hu, ?_⟩
  rw [mul_pow, mul_assoc, power_rate T hq, ← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg hL.le (rate_nonneg T _))
    ((mul_le_mul_of_nonneg_left hb.le hL.le).trans hl) _).trans
      (pow_le_of_le_one (by norm_num) (by norm_num) hq.ne')

variable [NormedAlgebra ℂ A] [CompleteSpace A]

theorem lowerRate.finite_quasi (h : lowerRate T ≠ ⊤) : Quasi T := by
  obtain ⟨q, hq, hq'⟩ := lowerRate.finite_subsequence h
  have hr := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hq
  have hc : Tendsto (fun n : ℕ => ‖T ^ (q n)‖ ^ (1 / (q n : ℝ))) atTop (𝓝 0) := by
    have hu := hr.mul hq'
    rw [zero_mul] at hu
    apply hu.congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply, rate]
    have hn' : 0 < (q n : ℝ) := by exact_mod_cast hn
    field_simp
  have hf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have he : spectralRadius ℂ T = 0 := by
    simpa using tendsto_nhds_unique (hf.comp hq) (ENNReal.tendsto_ofReal hc)
  rw [he] at hf
  have hl := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf
  unfold Quasi
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hl

end MathLab
