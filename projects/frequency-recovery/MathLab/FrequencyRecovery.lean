import MathLab.FrequencySeries

/-!
A quantitative recovery theorem with a fixed set of log increments.
A simultaneous Diophantine lower bound at every exponent above 1/d
gives every recovery exponent below d.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {d m r : ℕ} {a : Fin d → ℝ} {κ L δ t E σ : ℝ} {c : ℕ → ℂ} {g : ℕ → ℝ}

def Good (a : Fin d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 ≤ L ∧ Lower a L (1 / (d : ℝ) + ε)

def Recover (a : Fin d → ℝ) : Prop :=
  ∀ (σ δ : ℝ), 0 < σ → σ < (d : ℝ) → 0 < δ →
    ∀ (g : ℕ → ℝ) (c : ℕ → ℂ), (∀ i, δ ≤ |g i|) →
    (∀ s : ℝ, 0 ≤ s → s < 1 → Summable (weight g c s)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 0 < m → ∀ (t E : ℝ) (z : ℂ) (F : ℝ → ℂ),
      (∀ u ≥ t, ‖F u - mixture z c g u‖ ≤ E) →
      ‖average m (repeated d (steps a)) F t - z‖ ≤ E + C / (m : ℝ) ^ σ

theorem noisy_bound (hl : Lower a L κ) (ha : ∀ i, 0 ≤ a i)
    (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hm : 0 < m)
    (hδ : 0 < δ) (hg : ∀ i, δ ≤ |g i|) (hσ : 0 ≤ σ) (hr : σ ≤ (r : ℝ))
    (hw : Summable (weight g c (κ * σ))) {z : ℂ} {F : ℝ → ℂ}
    (he : ∀ u ≥ t, ‖F u - mixture z c g u‖ ≤ E) :
    ‖average m (repeated r (steps a)) F t - z‖ ≤
      E + (cost a L κ δ ^ σ * ∑' i, weight g c (κ * σ) i) / (m : ℝ) ^ σ := by
  have hb := exact_recovery hl hL hκ hm hδ hg hσ hr hw t z
  have ht := average_error hm (repeated_nonneg (steps_nonneg ha) r) he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (average m (repeated r (steps a))
    (mixture z c g) t) _).trans (add_le_add ht ?_)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hb

theorem Good.recover (h : Good a) (ha : ∀ i, 0 ≤ a i) : Recover a := by
  intro σ δ hσ hd hδ g c hg hw
  obtain ⟨κ, h₁, h₂⟩ := exists_between (one_div_lt_one_div_of_lt hσ hd)
  have hk : 0 < κ := lt_trans (one_div_pos.mpr (hσ.trans hd)) h₁
  obtain ⟨L, hL, hl⟩ := h (κ - 1 / (d : ℝ)) (by linarith)
  rw [add_sub_cancel] at hl
  have hw' := hw (κ * σ) (by positivity) ((lt_div_iff₀ hσ).mp h₂)
  refine ⟨cost a L κ δ ^ σ * ∑' i, weight g c (κ * σ) i, ?_, ?_⟩
  · exact mul_nonneg (Real.rpow_nonneg (cost_pos a hL κ hδ).le _)
      (tsum_nonneg (fun i => by unfold weight; positivity))
  · intro m hm t E z F he
    exact noisy_bound hl ha hL hk.le hm hδ hg hσ.le hd.le hw' he

def piSteps (d : ℕ) (i : Fin d) : ℝ := π ^ (i.val + 1)

theorem piSteps_pos (d : ℕ) (i : Fin d) : 0 ≤ piSteps d i := by
  unfold piSteps
  positivity

end MathLab.Frequencies
