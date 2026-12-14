import MathLab.FrequencyMirror
import MathLab.FrequencySinc

/-!
A finite two-sided average detects a sum of nonnegative terms.
Each individual tone has its own mass and frequency offset.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {m r : ℕ} {c g : ℕ → ℝ} {b : ℝ}

def measure (m r : ℕ) (b : ℝ) (c g : ℕ → ℝ) : ℝ :=
  let J := repeated r [b]
  (average m (J.map Neg.neg) (average m J (positive_sum c g)) 0).re

def piece (m r : ℕ) (b : ℝ) (c g : ℕ → ℝ) (i : ℕ) : ℝ :=
  c i * ‖pulse m (g i * b)‖ ^ (2*r)

theorem measure_eq (hm : 0 < m) (r : ℕ) (b : ℝ) (hc : Summable c)
    (hp : ∀ i, 0 ≤ c i) (g : ℕ → ℝ) :
    measure m r b c g = ∑' i, piece m r b c g i := by
  let J := repeated r [b]
  have hi := mirror_identity hm hc hp g J
  unfold measure
  dsimp only
  rw [hi, Complex.ofReal_re]
  apply tsum_congr
  intro i
  simp only [J, response_repeated, response, mul_one, norm_pow, piece]
  rw [← pow_mul, Nat.mul_comm r]

theorem piece_nonneg (hp : ∀ i, 0 ≤ c i) (i : ℕ) :
    0 ≤ piece m r b c g i := mul_nonneg (hp _) (by positivity)

theorem piece_le (hm : 0 < m) (hp : ∀ i, 0 ≤ c i) (i : ℕ) :
    piece m r b c g i ≤ c i :=
  mul_le_of_le_one_right (hp _) (pow_le_one₀ (norm_nonneg _) (pulse_le hm _))

theorem piece_summable (hm : 0 < m) (hc : Summable c) (hp : ∀ i, 0 ≤ c i) :
    Summable (piece m r b c g) :=
  Summable.of_nonneg_of_le (piece_nonneg hp) (piece_le hm hp) hc

theorem upper_count (hm : 0 < m) (r : ℕ) (hc : Summable c)
    (hp : ∀ i, 0 ≤ c i) (I : Finset ℕ) {w X : ℝ} (hX : 0 < X) (hπ : X ≤ π)
    (h₁ : ∀ i ∈ I, w ≤ c i) (h₂ : ∀ i ∈ I, (m : ℝ) * |π * (g i * b)| ≤ X) :
    (I.card : ℝ) * (w * sinc X ^ (2*r)) ≤ measure m r b c g := by
  have hx : 0 ≤ sinc X := by
    rw [sinc_of_ne_zero hX.ne']
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hX.le hπ) hX.le
  rw [measure_eq hm _ _ hc hp]
  calc
    _ = ∑ _i ∈ I, w * sinc X ^ (2*r) := by simp
    _ ≤ ∑ i ∈ I, piece m r b c g i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (h₁ i hi)
        (pow_le_pow_left₀ hx (pulse_lower hm (h₂ i hi) hπ) _)
        (pow_nonneg hx _) (hp _)
    _ ≤ _ := (piece_summable hm hc hp).sum_le_tsum I (fun i _ => piece_nonneg hp i)

end MathLab.Frequencies
