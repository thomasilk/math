import MathLab.FrameDensity

/-! Any fixed reduction of the leading logarithmic coefficient makes
the scaled deficit on the same family larger than every fixed constant. -/
noncomputable section
namespace MathLab.Fill
open Real Filter Topology

theorem exp_gain {x c K : ℝ} (hx : 4 ≤ x) (hc' : c < 1)
    (hx' : 16/(1-c) ≤ x) (hx'' : exp (12*K/(1-c)) ≤ x) :
    6*K < (1+2*x) * exp (-((1+8/x)*(c*log (1+2*x)))) := by
  have hp : 0 < x := by linarith
  have hi := sub_pos.mpr hc'
  have hg : 12*K/(1-c) ≤ log (1+2*x) :=
    (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have he : (1-c)/2 ≤ 1 - (1+8/x)*c := by
    have := (div_le_iff₀ hi).mp hx'
    field_simp
    linarith
  have hl : 0 ≤ log (1+2*x) := log_nonneg (by linarith)
  have hu : 6*K ≤ (1-(1+8/x)*c)*log (1+2*x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hl)
    linarith only [(div_le_iff₀ hi).mp hg]
  have ht := add_one_le_exp ((1-(1+8/x)*c)*log (1+2*x))
  rw [show (1-(1+8/x)*c)*log (1+2*x) =
    log (1+2*x)+(-((1+8/x)*(c*log (1+2*x)))) by ring, exp_add,
    exp_log (by positivity : 0 < 1+2*x)] at ht
  linarith only [hu, ht]

theorem star_budget_sharp {c : ℝ} (hc' : c < 1) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, t * active N / N ≤ c * log (1+2*(N:ℝ)) →
      K < N * (1-active N + active N * (((N^4-t).choose (N^3) : ℝ) / ((N^4).choose (N^3) : ℝ))) := by
  have hf := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hf.eventually (eventually_ge_atTop 4),
    hf.eventually (eventually_ge_atTop (16/(1-c))),
    hf.eventually (eventually_ge_atTop (exp (12*K/(1-c))))] with N hn hn' hn''
  intro t ht
  have hx : (4:ℝ) ≤ N := hn
  have hp : (0:ℝ) < N := by linarith
  have hL : 0 ≤ log (1+2*(N:ℝ)) := log_nonneg (by linarith)
  obtain ⟨hl, he⟩ := star_exponent hx (Nat.cast_nonneg _) ht
    (mul_le_of_le_one_left hL hc'.le)
  have hu : N^3 + t < N^4 := by exact_mod_cast hl
  have hr := star_ratio hu
  push_cast at hr
  have hv := (exp_le_exp.mpr (neg_le_neg he)).trans hr
  have hg := (exp_gain hx hc' hn' hn'').trans_le
    (mul_le_mul_of_nonneg_left hv (by positivity))
  have hl' : 1/2 ≤ active N := le_trans (by field_simp; linarith) (active_lower hx)
  have hu' : active N ≤ 1 := by unfold active; field_simp; nlinarith
  let z := (((N^4-t).choose (N^3) : ℝ) / ((N^4).choose (N^3) : ℝ))
  have hz : 0 ≤ z := by unfold z; positivity
  have hd : 1+2*(N:ℝ) ≤ 6*N*active N := by
    linarith only [hx, mul_le_mul_of_nonneg_left hl' hp.le]
  change K < N * (1-active N + active N*z)
  change 6*K < (1+2*(N:ℝ))*z at hg
  linarith only [hg, mul_le_mul_of_nonneg_right hd hz,
    mul_le_mul_of_nonneg_left hu' hp.le]

end MathLab.Fill

