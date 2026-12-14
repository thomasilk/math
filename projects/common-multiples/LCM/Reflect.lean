import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
Reflection handles negative real parts too. The zeros of the
cosine factor are precisely what forces the trivial-zero exclusion.
-/
namespace LCM
open Complex
open scoped Real

theorem cosine_nonzero {s : ℂ} (hs : s.re < 1 / 2) (h0 : s ≠ 0)
    (ht : ¬∃ n : ℕ, s = -2 * (n + 1)) :
    Complex.cos (π * (1-s) / 2) ≠ 0 := by
  intro hc
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : s = -2 * (k:ℂ) := by
    apply mul_left_cancel₀ hp
    linear_combination -2 * hk
  have hk0 : 0 ≤ k := by
    have hr := congrArg Complex.re he
    simp at hr
    have : (-1:ℝ) < k := by linarith
    have : (-1:ℤ) < k := by exact_mod_cast this
    omega
  lift k to ℕ using hk0
  cases k with
  | zero => exact h0 (by simpa using he)
  | succ k => exact ht ⟨k, by simpa using he⟩

theorem reflect_right
    (right : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hz ht _
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  rcases lt_trichotomy s.re (1/2) with hs|hs|hs
  · have hr : 1/2 < (1-s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have ha : 0 < (1-s).re := by linarith
    have hn : ∀ n : ℕ, 1-s ≠ -(n:ℂ) := by
      intro n h
      rw [h, Complex.neg_re, Complex.natCast_re] at ha
      have : (0:ℝ) ≤ n := by positivity
      linarith
    have h1 : 1-s ≠ 1 := by simpa using h0
    have he := riemannZeta_one_sub hn h1
    rw [sub_sub_cancel, hz] at he
    have hc := cosine_nonzero hs h0 ht
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnz : (2 * π : ℂ)^(-(1-s)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) hp))
    exact False.elim ((mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hnz) (Complex.Gamma_ne_zero_of_re_pos ha)) hc)
      (right (1-s) hr)) he.symm)
  · exact hs
  · exact False.elim (right s hs hz)

end LCM

