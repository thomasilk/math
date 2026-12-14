import MathLab.PhaseReturn
import Mathlib.Analysis.Normed.Group.Tannery

/-!
For positive coefficients all phases can return near 1 simultaneously
on a logarithmically dense set of sample locations. No independence of
frequencies is required.
-/
noncomputable section
namespace MathLab.Sampling
open Real Filter Topology

def oscillation (g c : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑' i, (c i : ℂ) * phase (g i) (log x)).re

variable {c g : ℕ → ℝ} {S : Set ℝ} {η K : ℝ}

theorem oscillation_le (g : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Summable c) (x : ℝ) :
    oscillation g c x ≤ ∑' i, c i := by
  let f (i : ℕ) := (c i : ℂ) * phase (g i) (log x)
  have he : (fun i => ‖f i‖) = c := by
    funext i
    unfold f
    rw [norm_mul, phase_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hc i)]
  have he' : Summable (fun i => ‖f i‖) := he.symm ▸ hs
  have hh := norm_tsum_le_tsum_norm he'
  rw [he] at hh
  exact (Complex.re_le_norm _).trans hh

theorem return_peak (g : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (hη : 0 < η) (hS : Covers S η K) :
    ∃ y : ℕ → ℝ, Tendsto y atTop atTop ∧ (∀ᶠ n in atTop, y n ∈ S) ∧
      Tendsto (fun n => oscillation g c (y n)) atTop (𝓝 (∑' i, c i)) := by
  obtain ⟨y, hy, hys, hyi⟩ := sample_return hη hS g
  let f (n i : ℕ) := (c i : ℂ) * phase (g i) (log (y n))
  have hlim (i : ℕ) : Tendsto (fun n => f n i) atTop (𝓝 (c i : ℂ)) := by
    simpa only [f, mul_one] using (hyi i).const_mul (c i : ℂ)
  have hb (n i : ℕ) : ‖f n i‖ ≤ c i := by
    unfold f
    rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (hc i)]
  have he := tendsto_tsum_of_dominated_convergence (f := f) (g := fun i => (c i : ℂ))
    hs hlim (Eventually.of_forall hb)
  rw [← Complex.ofReal_tsum] at he
  exact ⟨y, hy, hys, (Complex.continuous_re.tendsto _).comp he⟩

/-- An elementary real-valued formulation of a limsup at infinity on S.
Both the eventual upper bounds and witnesses beyond every cutoff are explicit. -/
def Peak (F : ℝ → ℝ) (S : Set ℝ) (M : ℝ) : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ z : ℝ in atTop, z ∈ S → F z ≤ M + ε) ∧
  ∀ ε > (0 : ℝ), ∀ X : ℝ, ∃ z ∈ S, X < z ∧ M - ε < F z

theorem exact_peak {F : ℝ → ℝ} (hc : ∀ i, 0 ≤ c i) (hs : Summable c)
    (hη : 0 < η) (hS : Covers S η K)
    (he : Tendsto (fun x => F x - oscillation g c x) atTop (𝓝 0)) :
    Peak F S (∑' i, c i) := by
  constructor
  · intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with x hx
    intro _
    have hl := oscillation_le g hc hs x
    change F x - oscillation g c x < ε at hx
    linarith only [hx, hl]
  · intro ε hε X
    obtain ⟨y, hy, hys, hyl⟩ := return_peak g hc hs hη hS
    have hlim : Tendsto (fun n => F (y n)) atTop (𝓝 (∑' i, c i)) := by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using (he.comp hy).add hyl
    have h₁ := hy.eventually (eventually_gt_atTop X)
    have h₂ := hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))
    obtain ⟨n, hn, hn₁, hn₂⟩ := (hys.and (h₁.and h₂)).exists
    exact ⟨y n, hn, hn₁, hn₂⟩

end MathLab.Sampling
