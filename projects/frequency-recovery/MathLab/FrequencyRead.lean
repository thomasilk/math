import MathLab.FrequencyRecovery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Select a frequency in the original signal, shift it to zero, then
estimate its coefficient by actual samples. If the coefficient counts
copies of a known positive weight, rounding eventually gives the count.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

open Filter Topology
variable {d : ℕ} {a : Fin d → ℝ} {ν δ : ℝ} {f : ℕ → ℝ} {c : ℕ → ℂ}
  {F : ℝ → ℂ} {z : ℂ}

def spectrum (ν : ℝ) (z : ℂ) (c : ℕ → ℂ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  z * turn (ν * t) + ∑' i, c i * turn (f i * t)

def shift (ν : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ := turn (-(ν * t)) * F t

def read (a : Fin d → ℝ) (m : ℕ) (ν : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  average m (repeated d (steps a)) (shift ν F) t

theorem shift_error (ν : ℝ) (F : ℝ → ℂ) (z : ℂ) (c : ℕ → ℂ) (f : ℕ → ℝ) (t : ℝ) :
    ‖shift ν F t - mixture z c (fun i => f i - ν) t‖ =
    ‖F t - spectrum ν z c f t‖ := by
  have he : turn (-(ν * t)) * spectrum ν z c f t = mixture z c (fun i => f i - ν) t := by
    rw [spectrum, mixture, mul_add, mul_left_comm _ z, ← turn_add, neg_add_cancel, turn_zero,
      mul_one, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro i
    rw [mul_left_comm _ (c i), ← turn_add, sub_mul, sub_eq_neg_add]
  rw [shift, ← he, ← mul_sub, norm_mul, turn_norm, one_mul]

theorem Recover.limit (h : Recover a) (hd : 0 < d) (hδ : 0 < δ)
    (hf : ∀ i, δ ≤ |f i - ν|)
    (hc : ∀ s : ℝ, 0 ≤ s → s < 1 → Summable (weight (fun i => f i - ν) c s))
    (he : Tendsto (fun u => ‖F u - spectrum ν z c f u‖) atTop (𝓝 0))
    {m : ℕ → ℕ} {t : ℕ → ℝ} (hm : Tendsto m atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => read a (m n) ν F (t n)) atTop (𝓝 z) := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨C, _, hC⟩ := h (1/2) δ (by norm_num) (by linarith) hδ _ _ hf hc
  have h₀ : Tendsto (fun n => (m n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := half_pos hε
  obtain ⟨T, hT⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hp))
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop T),
    (h₀.const_div_atTop C).eventually (gt_mem_nhds hp)] with n hn hn' hr
  rw [dist_eq_norm]
  have hB := hC (m n) hn (t n) (ε / 2) z (shift ν F)
    (fun s hs => by rw [shift_error]; exact (hT s (hn'.trans hs)).le)
  exact lt_of_le_of_lt hB (by linarith only [hr])

theorem copies {w : ℝ} (hw : 0 < w) (k : ℕ) {z : ℕ → ℂ}
    (h : Tendsto z atTop (𝓝 (((k : ℝ) * w : ℝ) : ℂ))) :
    ∀ᶠ n in atTop, round ((z n).re / w) = (k : ℤ) := by
  have he : Tendsto (fun n => (z n).re / w) atTop (𝓝 (k : ℝ)) := by
    simpa only [Function.comp_def, Complex.ofReal_re, mul_div_cancel_right₀ _ hw.ne']
      using ((Complex.continuous_re.tendsto _).comp h).div_const w
  filter_upwards [he.eventually (Ioo_mem_nhds
    (show (k : ℝ) - 1 / 2 < k by linarith) (show (k : ℝ) < k + 1 / 2 by linarith))]
    with n hn
  rw [round_eq_iff, Int.cast_natCast]
  exact ⟨hn.1.le, hn.2⟩

end MathLab.Frequencies
