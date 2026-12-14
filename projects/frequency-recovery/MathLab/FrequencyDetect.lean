import MathLab.FrequencyPositive
import MathLab.FrequencyRead

/-!
A frequency well away from every possible resonance produces a small
reading. At large frequencies, integration over a short interval supplies
a separate bound through one nonnegative sinc difference.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {m r : ℕ} {c g f : ℕ → ℝ} {b ν Y : ℝ}

def loss (c z : ℕ → ℝ) (i : ℕ) := 2 * c i * (1 - sinc (z i))

theorem loss_nonneg {z : ℕ → ℝ} (hp : ∀ i, 0 ≤ c i) (i : ℕ) :
    0 ≤ loss c z i :=
  mul_nonneg (mul_nonneg zero_le_two (hp _)) (sub_nonneg.mpr (sinc_le_one _))

theorem loss_sum (z : ℕ → ℝ) (hc : Summable c) (hp : ∀ i, 0 ≤ c i) :
    Summable (loss c z) := by
  refine Summable.of_nonneg_of_le (loss_nonneg hp) ?_ (hc.mul_left 4)
  intro i
  unfold loss
  nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_sinc (z i)) (hp i)]

theorem loss_large {z : ℕ → ℝ} (hp : ∀ i, 0 ≤ c i) (i : ℕ) (hz : 2 ≤ |z i|) :
    c i ≤ loss c z i := by
  have hn : z i ≠ 0 := by
    intro he
    rw [he, abs_zero] at hz
    norm_num at hz
  have hh : sinc (z i) ≤ 1 / 2 := (sinc_le_inv_abs hn).trans
    (by rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two hz)
  unfold loss
  nlinarith only [mul_le_mul_of_nonneg_left hh (hp i)]

theorem detect (hm : 0 < m) (r : ℕ) (hc : Summable c) (hp : ∀ i, 0 ≤ c i)
    (hy : 0 < Y) (hz : Y ≤ π / 2) (z : ℕ → ℝ)
    (ht : ∀ i, π / 2 < |π * (g i * b)| → 2 ≤ |z i|)
    (h : (1 / ((m : ℝ) * sin Y)) ^ (2*r) * ∑' i, c i
      + (∑' i, loss c z i) < measure m r b c g) :
    ∃ i, |π * (g i * b)| < Y := by
  by_contra! hsmall
  let R := (1 / ((m : ℝ) * sin Y)) ^ (2*r)
  have he : 0 < sin Y := sin_pos_of_pos_of_lt_pi hy (hz.trans_lt (by linarith [pi_pos]))
  have hR : 0 ≤ R := by unfold R; positivity
  have hs := loss_sum z hc hp
  have hd (i : ℕ) : piece m r b c g i ≤ R * c i + loss c z i := by
    rcases le_or_gt |π * (g i * b)| (π / 2) with hi | hi
    · refine le_add_of_le_of_nonneg ?_ (loss_nonneg hp _)
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (pulse_upper hm hy (hsmall i) hi) _) (hp i)
    · exact le_add_of_nonneg_of_le (mul_nonneg hR (hp _))
        ((piece_le hm hp i).trans (loss_large hp i (ht i hi)))
  apply h.not_ge
  rw [measure_eq hm _ _ hc hp]
  change _ ≤ R * (∑' i, c i) + _
  rw [← hc.tsum_mul_left, ← (hc.mul_left R).tsum_add hs]
  exact (piece_summable hm hc hp).tsum_le_tsum hd ((hc.mul_left R).add hs)

theorem shift_positive (ν : ℝ) (c f : ℕ → ℝ) :
    shift ν (positive_sum c f) = positive_sum c (fun i => f i - ν) := by
  funext t
  rw [shift, positive_sum, positive_sum, ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [mul_left_comm _ (c i : ℂ), ← turn_add, sub_mul, sub_eq_neg_add]

end MathLab.Frequencies
