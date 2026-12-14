import MathLab.LogWaves

/-!
Two bounds used in the sparse sampling argument. Absolute summability
controls the size. A further summable half moment controls changes between
nearby scales. Both estimates hold for arbitrary countable frequencies.
-/
noncomputable section
namespace MathLab.Sampling
open Real

variable {p c : ℕ → ℂ} {B x y : ℝ}

def signal (p c : ℕ → ℂ) (x : ℝ) : ℝ :=
  (∑' i, wave (p i) (c i) x).re

theorem series_bound (hp : ∀ i, (p i).re ≤ B) (hx : 1 ≤ x) (i : ℕ) :
    ‖wave (p i) (c i) x‖ ≤ ‖c i‖ * x ^ (B - 1) := by
  rw [wave_norm _ _ (zero_lt_one.trans_le hx)]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hx (sub_le_sub (hp i) le_rfl)) (norm_nonneg _)

theorem series_summable (hs : Summable fun i => ‖c i‖) (hp : ∀ i, (p i).re ≤ B)
    (hx : 1 ≤ x) : Summable fun i => wave (p i) (c i) x :=
  (hs.mul_right (x ^ (B - 1))).of_norm_bounded (series_bound hp hx)

theorem abs_signal (hs : Summable fun i => ‖c i‖) (hp : ∀ i, (p i).re ≤ B)
    (hx : 1 ≤ x) : |signal p c x| ≤ (∑' i, ‖c i‖) * x ^ (B - 1) := by
  have hc := hs.mul_right (x ^ (B - 1))
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (series_bound (c := c) hp hx) hc
  rw [← hs.tsum_mul_right]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (series_bound hp hx) hc))

theorem signal_shift (hs : Summable fun i => ‖c i‖)
    (hh : Summable fun i => ‖c i‖ * √‖p i - 1‖) (hp : ∀ i, (p i).re ≤ B)
    (hB : B ≤ 1) (hx : 1 ≤ x) (hxy : x ≤ y) :
    |signal p c y - signal p c x| ≤
      (∑' i, ‖c i‖ * √‖p i - 1‖) * (2 * x ^ (B - 1) * √(log y - log x)) := by
  let D := 2 * x ^ (B - 1) * √(log y - log x)
  have hc := hh.mul_right D
  have he (i : ℕ) := wave_shift (c i) hx hxy (hp i) hB
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hc
  unfold signal
  rw [← Complex.sub_re, ← (series_summable hs hp (hx.trans hxy)).tsum_sub
    (series_summable hs hp hx), ← hh.tsum_mul_right]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum he hc))

end MathLab.Sampling
