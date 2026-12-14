import MathLab.FrequencyPigeon
import MathLab.FrequencyRate
import MathLab.FrequencyRecovery

/-!
For any positive number of additional steps the uniform exponent cannot
exceed that number. The rates approaching the endpoint in turn imply
the simultaneous lower bound with an arbitrary small exponent loss.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

open Filter

variable {d : ℕ} {a : Fin d → ℝ} {σ : ℝ}

theorem Good.rate (h : Good a) (hs : 0 < σ) (hd : σ < (d : ℝ)) : Rate a σ := by
  refine (rate_iff hs hd.le).mpr ?_
  have hlt := one_div_lt_one_div_of_lt hs hd
  simpa only [add_sub_cancel] using h (1 / σ - 1 / (d : ℝ)) (sub_pos.mpr hlt)

theorem good_iff_rates (hd : 0 < d) :
    Good a ↔ ∀ σ : ℝ, 0 < σ → σ < (d : ℝ) → Rate a σ := by
  refine ⟨fun h _ hs he => h.rate hs he, ?_⟩
  intro h ε hε
  let κ := 1 / (d : ℝ) + ε
  have hk : 0 < κ := by unfold κ; positivity
  have hi : 1 / κ < (d : ℝ) :=
    (one_div_lt hk (by positivity)).mpr (by unfold κ; linarith)
  simpa only [one_div_one_div] using (h _ (one_div_pos.mpr hk) hi).lower (one_div_pos.mpr hk)

theorem Rate.le_dimension (h : Rate a σ) (hd : 0 < d) : σ ≤ (d : ℝ) := by
  by_contra! hσ
  have hd' : 0 < (d : ℝ) := by positivity
  obtain ⟨C, hC, h⟩ := h
  let K := ((d : ℝ) * (d + 1) * (2 * π))
  have hl := choose_length (hd'.trans hσ) (one_div_lt_one_div_of_lt hd' hσ)
    C K (by unfold K; positivity)
  have he : Tendsto (fun n : ℕ => (n : ℝ) ^ d) atTop atTop :=
    (tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, m, hm, hh, hr⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (he.eventually hl)).exists
  obtain ⟨q, p, hq, hb, hp⟩ := simultaneous a hn
  have hx : ((n : ℝ) ^ d) ^ (-(1 / (d : ℝ))) = 1 / n := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hd'.ne',
        Real.rpow_one, one_div]
  rw [hx] at hr
  exact hp.not_ge (near_contradiction hC (h m hm) (by positivity) hm hh hr q hq hb p)

end MathLab.Frequencies
