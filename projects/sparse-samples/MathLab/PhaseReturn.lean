import MathLab.SparseCover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Sequences

/-!
Arbitrary countably many frequencies admit a common sequence of return
times. Compactness gives a point of accumulation. Differences of widely
separated terms then approach the identity in every circle coordinate.
-/
noncomputable section
namespace MathLab.Sampling
open Real Filter Topology

def phase (g t : ℝ) : ℂ := Complex.exp ((↑(g * t) : ℂ) * Complex.I)

@[simp] theorem phase_zero (g : ℝ) : phase g 0 = 1 := by simp [phase]

@[simp] theorem phase_norm (g t : ℝ) : ‖phase g t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_add (g t u : ℝ) : phase g (t + u) = phase g t * phase g u := by
  unfold phase
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_sub (g t u : ℝ) : phase g (t - u) = phase g t / phase g u := by
  unfold phase
  rw [mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

theorem continuous_phase (g : ℝ) : Continuous (phase g) := by
  unfold phase
  fun_prop

theorem simultaneous (g : ℕ → ℝ) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      ∀ i, Tendsto (fun n => phase (g i) (t n)) atTop (𝓝 1) := by
  let v (n i : ℕ) := phase (g i) n
  let B : Set (ℕ → ℂ) := Set.univ.pi fun _ => Metric.sphere 0 1
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hv (n : ℕ) : v n ∈ B := fun i _ => by simp [v]
  obtain ⟨a, ha, f, hf, hs⟩ := hc.tendsto_subseq hv
  let t (n : ℕ) := (f (n + n) : ℝ) - f n
  refine ⟨t, tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ)), ?_⟩
  · intro n
    change (n : ℝ) ≤ (f (n + n) : ℝ) - f n
    rw [le_sub_iff_add_le]
    exact_mod_cast hf.add_le_nat n n
  · intro i
    have h₁ : Tendsto (fun n => phase (g i) (f n)) atTop (𝓝 (a i)) :=
      (tendsto_pi_nhds.mp hs) i
    have h₂ : Tendsto (fun n => phase (g i) (f (n + n))) atTop (𝓝 (a i)) :=
      h₁.comp (tendsto_id.atTop_add_atTop tendsto_id)
    have hne : a i ≠ 0 := by
      have hh := ha i (Set.mem_univ _)
      simp only [Metric.mem_sphere, dist_zero_right] at hh
      exact norm_ne_zero_iff.mp (by rw [hh]; norm_num)
    have hq := h₂.div h₁ hne
    rw [div_self hne] at hq
    simp only [t, phase_sub]
    exact hq

end MathLab.Sampling

namespace MathLab.Sampling
open Real Filter Topology

/-- Move a sequence of real times to sampled scales with asymptotically
zero displacement in logarithmic time. -/
theorem move_to_samples {S : Set ℝ} {K η : ℝ} (hη : 0 < η) (hS : Covers S η K)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ y : ℕ → ℝ, Tendsto y atTop atTop ∧ (∀ᶠ n in atTop, y n ∈ S) ∧
      Tendsto (fun n => log (y n) - t n) atTop (𝓝 0) := by
  have hx := Real.tendsto_exp_atTop.comp ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually hS)
  have he (n : ℕ) : ∃ y, N ≤ n → y ∈ S ∧ exp (t n) ≤ y ∧
      log y - t n ≤ K * exp (t n) ^ (-η) := by
    by_cases hn : N ≤ n
    · obtain ⟨y, hy, hx', h⟩ := hN n hn
      refine ⟨y, fun _ => ⟨hy, hx', ?_⟩⟩
      simpa only [Function.comp_apply, log_exp] using h
    · exact ⟨0, fun h => False.elim (hn h)⟩
  choose y hy using he
  have hev := (eventually_ge_atTop N).mono (fun n hn => hy n hn)
  refine ⟨y, tendsto_atTop_mono' atTop (hev.mono fun _ h => h.2.1) hx,
    hev.mono (fun _ h => h.1), ?_⟩
  have hlim := ((tendsto_rpow_neg_atTop hη).comp hx).const_mul K
  rw [mul_zero] at hlim
  refine tendsto_const_nhds.squeeze' hlim ?_ (hev.mono fun _ h => h.2.2)
  exact hev.mono fun n h => sub_nonneg.mpr (by
    simpa only [log_exp] using log_le_log (exp_pos _) h.2.1)

theorem sample_return {S : Set ℝ} {K η : ℝ} (hη : 0 < η) (hS : Covers S η K)
    (g : ℕ → ℝ) :
    ∃ y : ℕ → ℝ, Tendsto y atTop atTop ∧ (∀ᶠ n in atTop, y n ∈ S) ∧
      ∀ i, Tendsto (fun n => phase (g i) (log (y n))) atTop (𝓝 1) := by
  obtain ⟨t, ht, hrt⟩ := simultaneous g
  obtain ⟨y, hy, hys, hylog⟩ := move_to_samples hη hS ht
  refine ⟨y, hy, hys, fun i => ?_⟩
  have hf := (hrt i).mul (((continuous_phase (g i)).tendsto 0).comp hylog)
  simpa only [Function.comp_apply, phase_zero, mul_one, ← phase_add, add_sub_cancel] using hf

end MathLab.Sampling
