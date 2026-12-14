module

public import MathLab.WaveBlend
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The contrast with single powers is sharp in three dimensions. As few
as two fixed powers, 0 and 2, already permit an infinite collinear example
when the positive coefficient of the second power can depend on the pair. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Metric MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem ray (hd : Module.finrank ℝ E = 2*m+1) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℕ → E, (∃ e : E, ‖e‖ = 1 ∧ ∀ j, z j = (j:ℝ) • (r • e)) ∧
      ∀ i j, i ≠ j → ∃ n : ℕ, 1 ≤ n ∧ ‖z i - z j‖ = n*r := by
  let e := (stdOrthonormalBasis ℝ E) ⟨0,by omega⟩
  have he : ‖e‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  let z := fun i : ℕ => (i:ℝ) • (r • e)
  have hz (i j : ℕ) (h : j < i) : ∃ n : ℕ, 1 ≤ n ∧ ‖z i-z j‖ = n*r := by
    refine ⟨i-j,by omega,?_⟩
    rw [show z i-z j = ((i:ℝ)-j) • (r • e) by rw [sub_smul],
      norm_smul,norm_smul,he,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,
      Nat.cast_sub h.le,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)),mul_one]
  refine ⟨z,⟨e,he,fun _ => rfl⟩,fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h|h
  · rw [norm_sub_rev]
    exact hz _ _ h
  exact hz _ _ h

theorem many (hd : Module.finrank ℝ E = 2*m+1) :
    ∃ z : ℕ → E, Function.Injective z ∧ ∀ i j, i ≠ j →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ blend 3 a b c (z i-z j) = 0 := by
  let r := threshold m+1
  have hn : 0 ≤ threshold m := Real.sqrt_nonneg _
  have hr : 0 < r := by unfold r;linarith
  obtain ⟨z,_,hz⟩ := ray hd hr
  have he (i j : ℕ) (hij : i ≠ j) : threshold m < ‖z i-z j‖ := by
    obtain ⟨n,h,h'⟩ := hz i j hij
    rw [h']
    exact lt_of_lt_of_le (by unfold r;linarith : threshold m < r)
      (le_mul_of_one_le_left hr.le (by exact_mod_cast h))
  refine ⟨z,?_,fun i j h => blended hd _ (he i j h)⟩
  intro i j h
  by_contra hij
  have h' := hn.trans_lt (he i j hij)
  rw [h,sub_self,norm_zero] at h'
  exact lt_irrefl _ h'

theorem special_cancel (r : ℝ) (hz : band r 0 = 0) :
    ↑(24*r^2-360 : ℝ) * band r 1 + (0:ℂ) * band r 2 +
      (r:ℂ)^4 * band r 3 = 0 := by
  have h₀ := three_terms r 0
  have h₁ := three_terms r 1
  norm_num [A,B,hz] at h₀ h₁
  push_cast
  linear_combination 30*h₀ + (r:ℂ)^2*h₁

theorem two_only (hd : Module.finrank ℝ E = 3) :
    ∃ z : ℕ → E, Function.Injective z ∧
      (∃ e : E, ‖e‖ = 1 ∧ ∀ j, z j = (j:ℝ) • ((2*Real.pi) • e)) ∧
      ∀ i j, i ≠ j → ∃ c : ℝ, 0 < c ∧ blend 2 1 0 c (z i-z j) = 0 := by
  obtain ⟨z,heq,hz⟩ := ray (m := 1) hd (show 0 < 2*Real.pi by positivity)
  have he (i j : ℕ) (hij : i ≠ j) : 4 < ‖z i-z j‖ ∧ band ‖z i-z j‖ 0 = 0 := by
    obtain ⟨n,h,h'⟩ := hz i j hij
    have hh : 4 < ‖z i-z j‖ := by
      rw [h']
      exact lt_of_lt_of_le (by linarith [Real.pi_gt_three] : 4 < 2*Real.pi)
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast h))
    refine ⟨hh,(osc_slice 0 (by linarith : 0 < ‖z i-z j‖)).mpr ?_⟩
    rw [h',← mul_assoc,osc]
    simpa using Real.sin_nat_mul_pi (n*2)
  refine ⟨z,?_,heq,fun i j hij => ?_⟩
  · intro i j h
    by_contra hij
    have h' := (he i j hij).1
    rw [h,sub_self,norm_zero] at h'
    norm_num at h'
  obtain ⟨hl,hh⟩ := he i j hij
  let r := ‖z i-z j‖
  let a := (24*r^2-360)/mass (Cross 1) 0
  let b := r^4/mass (Cross 1) 2
  have ha : 0 < a := div_pos (by unfold r;nlinarith) (mass_pos _)
  have hb : 0 < b := div_pos (pow_pos (lt_trans (by norm_num) hl) 4) (mass_pos _)
  have hx : blend 2 a 0 b (z i-z j) = 0 := by
    have h := blend_zero (m := 1) hd 2 (24*r^2-360) 0 (r^4) (z i-z j)
      (by rw [ofReal_zero,ofReal_pow];exact special_cancel r hh)
    rwa [zero_div] at h
  refine ⟨b/a,div_pos hb ha,?_⟩
  simp only [blend_values,ofReal_one,ofReal_zero,ofReal_div,one_mul,zero_mul,add_zero] at hx ⊢
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr ha.ne')
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (ofReal_ne_zero.mpr ha.ne'),mul_zero]
  exact hx

end MathLab.Waves

