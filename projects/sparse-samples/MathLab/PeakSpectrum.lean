import MathLab.PeakSum
import MathLab.SampleSpectrum

/-!
Sharp alternatives in the two cases needed in the prime application.
On the critical line the limiting peaks are the sum of the coefficients.
If a pole lies to its right there is no finite upper limit.
-/
noncomputable section
namespace MathLab.Sampling
open Real Filter Topology

theorem critical_wave {p : ℂ} (c : ℝ) {x : ℝ} (hx : 0 < x) (hp : p.re = 1 / 2) :
    (↑(√x) : ℂ) * wave p c x = (c : ℂ) * phase p.im (log x) := by
  rw [wave, mul_left_comm, phase, sqrt_eq_rpow, rpow_def_of_pos hx, Complex.ofReal_exp,
    ← Complex.exp_add]
  have h : p = ↑((1 : ℝ) / 2) + (p.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hp]
  congr 2
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  conv_lhs => lhs; rhs; rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  conv_lhs => rhs; rhs; lhs; rw [h]
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

variable {p c : ℕ → ℂ} {a : ℕ → ℝ} {S : Set ℝ} {R : ℝ → ℝ} {η K : ℝ}

theorem scaled_signal (p : ℕ → ℂ) (a : ℕ → ℝ) (hp : ∀ i, (p i).re = 1 / 2)
    {x : ℝ} (hx : 0 < x) :
    √x * signal p (fun i => (a i : ℂ)) x = oscillation (fun i => (p i).im) a x := by
  have he : (↑(√x) : ℂ) * (∑' i, wave (p i) (a i) x) =
      ∑' i, (a i : ℂ) * phase (p i).im (log x) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => critical_wave (a i) hx (hp i)
  simpa only [signal, oscillation, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using congrArg Complex.re he

theorem critical_peak (hp : ∀ i, (p i).re = 1 / 2)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (hη : 0 < η) (hS : Covers S η K)
    (he : Tendsto (fun x => √x * (R x - signal p (fun i => (a i : ℂ)) x)) atTop (𝓝 0)) :
    Peak (fun x => √x * R x) S (∑' i, a i) := by
  refine exact_peak (g := fun i => (p i).im) ha hs hη hS (he.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [mul_sub, scaled_signal p a hp hx]

theorem unbounded_peaks (hs : Summable fun i => ‖c i‖)
    (hh : Summable fun i => ‖c i‖ * √‖p i - 1‖) (hr : Approx R p c)
    (hp : ∀ i, (p i).re ≤ 1) (hη : 0 < η) (hK : 0 ≤ K) (hS : Covers S η K)
    (hdetect : ∀ b : ℝ, 1 / 2 < b → b < 1 → Upper R b → ∀ i, (p i).re ≤ b)
    (hoff : ∃ i, 1 / 2 < (p i).re) :
    ∀ A X : ℝ, ∃ z ∈ S, X < z ∧ A < √z * R z := by
  intro A X
  by_contra! h
  obtain ⟨i, hi⟩ := hoff
  apply hi.not_ge
  refine (sparse_iff hs hh hr hp hη hK hS le_rfl (by norm_num) hdetect).mp ?_ i
  refine ⟨|A|, abs_nonneg _, ?_⟩
  filter_upwards [eventually_gt_atTop X, eventually_gt_atTop (0 : ℝ)] with z hz hz'
  intro hS'
  have he := (h z hS' hz).trans (le_abs_self A)
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by ring, rpow_neg hz'.le, ← sqrt_eq_rpow,
    ← div_eq_mul_inv, le_div_iff₀ (sqrt_pos.mpr hz'), mul_comm]
  exact he

end MathLab.Sampling
