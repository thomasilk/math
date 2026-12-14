import MathLab.FrequencyRead
import MathLab.FrequencyBarrier
import OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation

/-!
Direct application of the simultaneous approximation theorem from
OpenAI's arithmetic tensor project. The analytic input specifying which
measurements have the required wave expansion belongs to the paper.
-/
namespace MathLab.Frequencies
open Filter Topology OAI.NumberTheory.Transcendence.CurvePeriods

theorem pi_good (d : ℕ) (hd : 1 ≤ d) : Good (piSteps d) := by
  intro ε hε
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (PiApproximation.simultaneous_approximation d hd ε hε)
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro H hH q hq hqH p
  have hx : 1 ≤ max 1 L := le_max_left _ _
  have hx' : H ≤ max 1 L * H := le_mul_of_one_le_left (by linarith) hx
  have hm : L ≤ max 1 L * H :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (by linarith) hH)
  have ht := (hL _ hm).1 q hq (hqH.trans hx') p
  rw [show -(1 / (d : ℝ) + ε) = -(1 / (d : ℝ)) - ε by ring]
  exact ht

theorem pi_recovery (d : ℕ) (hd : 1 ≤ d) : Recover (piSteps d) :=
  (pi_good d hd).recover (piSteps_pos d)

theorem pi_rate (d : ℕ) (hd : 1 ≤ d) (σ : ℝ) (hs : 0 < σ) (hσ : σ < (d : ℝ)) :
    Rate (piSteps d) σ :=
  (pi_good d hd).rate hs hσ

theorem pi_copies (d : ℕ) (hd : 1 ≤ d)
    (ν δ w : ℝ) (k : ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ) (F : ℝ → ℂ)
    (hδ : 0 < δ) (hw : 0 < w) (hf : ∀ i, δ ≤ |f i - ν|)
    (hc : ∀ s : ℝ, 0 ≤ s → s < 1 → Summable (weight (fun i => f i - ν) c s))
    (he : Tendsto (fun u => ‖F u - spectrum ν (((k : ℝ) * w : ℝ) : ℂ) c f u‖)
      atTop (𝓝 0)) (m : ℕ → ℕ) (t : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (ht : Tendsto t atTop atTop) :
    ∀ᶠ n in atTop, round ((read (piSteps d) (m n) ν F (t n)).re / w) = (k : ℤ) :=
  copies hw k ((pi_recovery d hd).limit hd hδ hf hc he hm ht)

#print axioms pi_good
#print axioms pi_recovery
#print axioms pi_rate
#print axioms pi_copies
end MathLab.Frequencies
