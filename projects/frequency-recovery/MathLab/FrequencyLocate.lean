import MathLab.FrequencyTail

/-!
Two tests on a real or complex curve F. The data are its finitely many
shifted values, its value at zero and a short-interval drop estimate.
The nonnegative expansion is the analytic assumption.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {m : ℕ} {c f : ℕ → ℝ} {ν b h D Y : ℝ} {F : ℝ → ℂ}

def two_sided (m r : ℕ) (b ν : ℝ) (F : ℝ → ℂ) : ℝ :=
  let J := repeated r [b]
  (average m (J.map Neg.neg) (average m J (shift ν F)) 0).re

theorem two_sided_eq (m r : ℕ) (b ν : ℝ) (hf : F = positive_sum c f) :
    two_sided m r b ν F = measure m r b c (fun i => f i - ν) := by
  rw [two_sided, hf, shift_positive]
  rfl

theorem count_interval (hm : 0 < m) (r : ℕ) (hc : Summable c) (hp : ∀ i, 0 ≤ c i)
    (hf : F = positive_sum c f) (I : Finset ℕ) {w X : ℝ} (hX : 0 < X) (hπ : X ≤ π)
    (h₁ : ∀ i ∈ I, w ≤ c i)
    (h₂ : ∀ i ∈ I, (m : ℝ) * |π * ((f i - ν) * b)| ≤ X) :
    (I.card : ℝ) * (w * sinc X ^ (2*r)) ≤ two_sided m r b ν F := by
  rw [two_sided_eq m r b ν hf]
  exact upper_count hm r hc hp I hX hπ h₁ h₂

theorem at_zero (c f : ℕ → ℝ) :
    (positive_sum c f 0).re = ∑' i, c i := by
  simp only [positive_sum, mul_zero, turn_zero, mul_one, ← Complex.ofReal_tsum, Complex.ofReal_re]

theorem find_tone (hm : 0 < m) (r : ℕ) (hc : Summable c) (hp : ∀ i, 0 ≤ c i)
    (hf : F = positive_sum c f) (hy : 0 < Y) (hz : Y ≤ π / 2)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F 0).re - (F (h*t)).re ≤ D)
    (ht : ∀ i, π / 2 < |π * ((f i - ν) * b)| → 2 ≤ |2 * π * (f i * h)|)
    (he : (1 / ((m : ℝ) * sin Y)) ^ (2*r) * (F 0).re + 2 * D < two_sided m r b ν F) :
    ∃ i, |π * ((f i - ν) * b)| < Y := by
  rw [two_sided_eq m r b ν hf, hf, at_zero] at he
  have hb' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑' i, c i) - (positive_sum c f (h*t)).re ≤ D := by
    intro t h'
    simpa only [hf, at_zero] using hb t h'
  apply detect hm r hc hp hy hz _ ht
  exact lt_of_le_of_lt (add_le_add le_rfl (bound_loss hc hp hb')) he

end MathLab.Frequencies
