import MathLab.FrequencyBarrier

/-!
For the converse it is enough to test the square of the response at
positive integer frequencies. The square will arise from a second mean.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {d : ℕ} {a : Fin d → ℝ} {σ : ℝ}

def SquareRate (a : Fin d → ℝ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ u : ℝ, 1 ≤ u →
    (m : ℝ) ^ σ * ‖response m u (repeated d (steps a))‖ ^ 2 ≤ C * u

theorem SquareRate.lower (h : SquareRate a σ) (hs : 0 < σ) :
    ∃ L : ℝ, 1 ≤ L ∧ Lower a L (1 / σ) := by
  obtain ⟨C, hC, h⟩ := h
  let K := ((d : ℝ) * (d + 1) * (2 * π))
  obtain ⟨L, hL, hlen⟩ := length_at_rate hs
    (by positivity : 0 ≤ 2 * C) (show 0 ≤ K by unfold K; positivity)
  refine ⟨L, hL, ?_⟩
  intro H hH q hq hb p
  obtain ⟨m, hm, hl, hr⟩ := hlen H hH
  by_contra! hsmall
  have he := (discrete_near hm (by positivity) q p hsmall.le).trans hr
  have hw : 1 / 4 ≤ ‖response m q (repeated d (steps a))‖ ^ 2 := by
    have hh := norm_sub_norm_le (1 : ℂ) (response m q (repeated d (steps a)))
    rw [norm_one, norm_sub_rev] at hh
    have hh' : 1 / 2 ≤ ‖response m q (repeated d (steps a))‖ := by linarith only [he, hh]
    nlinarith only [hh']
  have hu := h m hm q (by exact_mod_cast hq)
  have hk := (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ (m : ℝ) ^ σ)).trans (hu.trans (mul_le_mul_of_nonneg_left hb hC))
  linarith only [hl, hk]

theorem square_rate_iff (hs : 0 < σ) (hd : σ ≤ (d : ℝ)) :
    SquareRate a σ ↔ Rate a σ := by
  refine ⟨fun h => (rate_iff hs hd).mpr (h.lower hs), ?_⟩
  rintro ⟨C, hC, h⟩
  refine ⟨C, hC, ?_⟩
  intro m hm u hu
  have hu' := zero_le_one.trans hu
  have hh := h m hm u (by rwa [abs_of_nonneg hu'])
  rw [abs_of_nonneg hu'] at hh
  exact (mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) (response_le hm u _))
    (by positivity)).trans hh

end MathLab.Frequencies
