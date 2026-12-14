import MathLab.FrequencyMean
import MathLab.FrequencyBound

/-!
Repeated uniform sampling of a series of waves which has a spectral gap.
The desired frequency has been shifted to zero. The estimate also allows
a uniform error in all subsequent readings.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {d m r : ℕ} {a : Fin d → ℝ} {κ L δ t E σ : ℝ} {c : ℕ → ℂ} {g : ℕ → ℝ}

def mixture (z : ℂ) (c : ℕ → ℂ) (g : ℕ → ℝ) (s : ℝ) : ℂ :=
  z + ∑' i, c i * turn (g i * s)

theorem filtered_norm (hm : 0 < m) (t : ℝ) (J : List ℝ) (u : ℝ) (z : ℂ) :
    ‖z * turn (u * t) * response m u J‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_mul, turn_norm, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (response_le hm _ _)

theorem avg_sum (hm : 0 < m) (J : List ℝ)
    (hc : Summable fun i => ‖c i‖) (g : ℕ → ℝ) (t : ℝ) :
    average m J (fun s => ∑' i, c i * turn (g i * s)) t =
      ∑' i, c i * turn (g i * t) * response m (g i) J := by
  induction J generalizing t with
  | nil => simp [average, response]
  | cons b J ih =>
    rw [average]
    simp_rw [ih]
    let f (l i : ℕ) := c i * turn (g i * (t + b * l)) * response m (g i) J
    have hs : ∀ l ∈ Finset.range m, Summable (f l) :=
      fun l _ => hc.of_norm_bounded fun i => filtered_norm hm _ _ _ _
    rw [← Summable.tsum_finsetSum hs, ← tsum_div_const]
    apply tsum_congr
    intro i
    have hh := average_tone m (g i) (c i) (b :: J) t
    rw [average] at hh
    simp_rw [average_tone] at hh
    exact hh

def weight (g : ℕ → ℝ) (c : ℕ → ℂ) (s : ℝ) (i : ℕ) :=
  ‖c i‖ * (1 + |g i|) ^ s

theorem weighted_base {s : ℝ} (hs : 0 ≤ s) (hw : Summable (weight g c s)) :
    Summable fun i => ‖c i‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow (by simp) hs)) hw

theorem exact_recovery (hl : Lower a L κ) (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hm : 0 < m)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ |g i|) (hσ : 0 ≤ σ) (hr : σ ≤ (r : ℝ))
    (hw : Summable (weight g c (κ * σ))) (t : ℝ) (z : ℂ) :
    (m : ℝ) ^ σ * ‖average m (repeated r (steps a)) (mixture z c g) t - z‖ ≤
      cost a L κ δ ^ σ * ∑' i, weight g c (κ * σ) i := by
  let J := repeated r (steps a)
  let f (i : ℕ) := c i * turn (g i * t) * response m (g i) J
  have hc := weighted_base (mul_nonneg hκ hσ) hw
  have hs : Summable (fun i => ‖f i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => filtered_norm hm t J (g i) (c i)) hc
  change _ * ‖average m J (fun s => z + ∑' i, c i * turn (g i * s)) t - z‖ ≤ _
  rw [average_add, average_const hm, avg_sum hm J hc, add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs)
    (by positivity : 0 ≤ (m : ℝ) ^ σ)).trans ?_
  rw [← hs.tsum_mul_left, ← hw.tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hs.mul_left _) (hw.mul_left _)
  intro i
  simp only [f, J, weight, norm_mul, turn_norm, mul_one]
  have hi := mul_le_mul_of_nonneg_left (power_bound hl hL hκ hm hδ (hg i) hσ hr)
    (norm_nonneg (c i))
  rwa [mul_left_comm ‖c i‖, mul_left_comm ‖c i‖ (cost _ _ _ _ ^ σ)] at hi

end MathLab.Frequencies
