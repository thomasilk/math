import MathLab.FrequencyResonance
import MathLab.FrequencyBound
import MathLab.FrequencyHeight

/-!
Sharp equivalence for a single wave of arbitrary frequency and amplitude
bounded by the inverse of that frequency. The constant may depend on the
chosen steps. It must work at once for every test frequency and length.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {d : ℕ} {a : Fin d → ℝ} {σ κ L : ℝ}

def Rate (a : Fin d → ℝ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ u : ℝ, 1 ≤ |u| →
    (m : ℝ) ^ σ * ‖response m u (repeated d (steps a))‖ ≤ C * |u|

theorem Lower.rate (h : Lower a L κ) (hL : 1 ≤ L) (hk : 0 ≤ κ)
    (hs : 0 ≤ σ) (hd : σ ≤ (d : ℝ)) (he : κ * σ ≤ 1) : Rate a σ := by
  let C := cost a L κ 1
  have hc : 0 < C := cost_pos a hL κ one_pos
  refine ⟨C ^ σ * 2, by positivity, ?_⟩
  intro m hm u hu
  have ht := power_bound h hL hk hm one_pos hu hs hd
  refine ht.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc.le _)
  have he' := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + |u| by simp) he
  rw [Real.rpow_one] at he'
  linarith only [he', hu]

theorem near_contradiction {C H η : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (h : ∀ u : ℝ, 1 ≤ |u| → (m : ℝ) ^ σ * ‖response m u (repeated d (steps a))‖ ≤ C * |u|)
    (hη : 0 ≤ η) (hm : 0 < m) (hl : 2 * C * H < (m : ℝ) ^ σ)
    (hr : ((d : ℝ) * (d + 1) * (2 * π)) * η * m ≤ 1 / 2)
    (q : ℤ) (hq : 1 ≤ q) (hb : (q : ℝ) ≤ H) (p : Fin d → ℤ) :
    η ≤ ‖fun i => (q : ℝ) * a i - p i‖ := by
  by_contra! hsmall
  have he := (discrete_near hm hη q p hsmall.le).trans hr
  have hw : 1 / 2 ≤ ‖response m q (repeated d (steps a))‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) (response m q (repeated d (steps a)))
    rw [norm_one, norm_sub_rev] at hh
    linarith only [he, hh]
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have heq : |(q : ℝ)| = (q : ℝ) := abs_of_pos (zero_lt_one.trans_le hq')
  have hu := h q (by rwa [heq])
  rw [heq] at hu
  have hk := (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ (m : ℝ) ^ σ)).trans (hu.trans (mul_le_mul_of_nonneg_left hb hC))
  linarith only [hl, hk]

theorem Rate.lower (h : Rate a σ) (hs : 0 < σ) :
    ∃ L : ℝ, 1 ≤ L ∧ Lower a L (1 / σ) := by
  obtain ⟨C, hC, h⟩ := h
  let K := ((d : ℝ) * (d + 1) * (2 * π))
  obtain ⟨L, hL, hlen⟩ := length_at_rate hs hC (show 0 ≤ K by unfold K; positivity)
  refine ⟨L, hL, ?_⟩
  intro H hH q hq hb p
  obtain ⟨m, hm, hl, hr⟩ := hlen H hH
  exact near_contradiction hC (h m hm) (by positivity) hm hl hr q hq hb p

theorem rate_iff (hs : 0 < σ) (hd : σ ≤ (d : ℝ)) :
    Rate a σ ↔ ∃ L : ℝ, 1 ≤ L ∧ Lower a L (1 / σ) := by
  refine ⟨fun h => h.lower hs, ?_⟩
  rintro ⟨L, hL, h⟩
  exact h.rate hL (by positivity) hs.le hd (div_mul_cancel₀ _ hs.ne').le

end MathLab.Frequencies
