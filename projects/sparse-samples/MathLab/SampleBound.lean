import MathLab.SparseCover

/-!
Transferring upper bounds from the sampled scales to all large arguments.
The exponent improves even if the rightmost real part is only a supremum.
-/
noncomputable section
namespace MathLab.Sampling
open Real Filter

variable {p c : ℕ → ℂ} {B β b x y η K : ℝ} {S : Set ℝ} {R : ℝ → ℝ}

theorem scale_shift (hx : 1 ≤ x) (hK : 0 ≤ K) (hgap : log y - log x ≤ K * x ^ (-η))
    (hb : B - η / 2 ≤ b) :
    2 * x ^ (B - 1) * √(log y - log x) ≤ 2 * √K * x ^ (b - 1) := by
  have hp := zero_lt_one.trans_le hx
  calc 2 * x ^ (B - 1) * √(log y - log x) ≤
      2 * x ^ (B - 1) * √(K * x ^ (-η)) :=
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt hgap) (by positivity)
    _ = 2 * √K * x ^ ((B - η / 2) - 1) := by
      rw [sqrt_mul hK, sqrt_eq_rpow (x ^ (-η)), ← rpow_mul hp.le,
        show B - η / 2 - 1 = B - 1 + -η * (1 / 2) by ring, rpow_add hp]
      ring
    _ ≤ 2 * √K * x ^ (b - 1) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx (sub_le_sub hb le_rfl)) (by positivity)

theorem shift_bound (hs : Summable fun i => ‖c i‖)
    (hh : Summable fun i => ‖c i‖ * √‖p i - 1‖) (hp : ∀ i, (p i).re ≤ B)
    (hB : B ≤ 1) (hx : 1 ≤ x) (hxy : x ≤ y) (hK : 0 ≤ K)
    (hgap : log y - log x ≤ K * x ^ (-η)) (hb : B - η / 2 ≤ b) :
    |signal p c y - signal p c x| ≤
      ((∑' i, ‖c i‖ * √‖p i - 1‖) * (2 * √K)) * x ^ (b - 1) := by
  rw [mul_assoc]
  exact (signal_shift hs hh hp hB hx hxy).trans
    (mul_le_mul_of_nonneg_left (scale_shift hx hK hgap hb) (tsum_nonneg fun _ => by positivity))

theorem transfer (hs : Summable fun i => ‖c i‖)
    (hh : Summable fun i => ‖c i‖ * √‖p i - 1‖)
    (hr : Approx R p c) (hp : ∀ i, (p i).re ≤ B) (hB : B ≤ 1)
    (hK : 0 ≤ K) (hS : Covers S η K)
    (hβ : 1 / 2 ≤ β) (hβ' : β ≤ 1) (hU : UpperOn R S β)
    (hb₁ : β ≤ b) (hb₂ : B - η / 2 ≤ b) :
    Upper R b := by
  obtain ⟨A, hA, hAs⟩ := hU
  obtain ⟨E, hE, hEs⟩ := hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hAs.and hEs)
  let M := (∑' i, ‖c i‖ * √‖p i - 1‖) * (2 * √K)
  have hm : 0 ≤ M := mul_nonneg (tsum_nonneg fun _ => by positivity) (by positivity)
  refine ⟨A + 2 * E + M, by positivity, ?_⟩
  filter_upwards [hS, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop N] with x hx hx₁ hxN
  obtain ⟨y, hy, hxy, hgap⟩ := hx
  have hx' := zero_lt_one.trans_le hx₁
  have h₁ := (hN x hxN).2
  obtain ⟨h₂, h₃⟩ := hN y (hxN.trans hxy)
  have h₄ := shift_bound hs hh hp hB hx₁ hxy hK hgap hb₂
  have e₁ : x ^ ((1 : ℝ) / 2 - 1) ≤ x ^ (b - 1) :=
    rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  have e₂ := (rpow_le_rpow_of_nonpos hx' hxy (by norm_num : (1 : ℝ) / 2 - 1 ≤ 0)).trans e₁
  have e₃ : y ^ (β - 1) ≤ x ^ (b - 1) := (rpow_le_rpow_of_nonpos hx' hxy
    (sub_nonpos.mpr hβ')).trans (rpow_le_rpow_of_exponent_le hx₁ (by linarith))
  have b₁ := (abs_le.mp h₁).2.trans (mul_le_mul_of_nonneg_left e₁ hE)
  have b₂ := (h₂ hy).trans (mul_le_mul_of_nonneg_left e₃ hA)
  have b₃ := (abs_le.mp (h₃.trans (mul_le_mul_of_nonneg_left e₂ hE))).1
  have b₄ : -(M * x ^ (b - 1)) ≤ signal p c y - signal p c x := (abs_le.mp h₄).1
  linarith only [b₁, b₂, b₃, b₄]

end MathLab.Sampling
