import MathLab.FrameStars

/-! A family of coordinate examples. For N=b² take m=N⁴ labels,
k=N³ labels per coordinate, and the indicated fraction of coordinates
active. This yields an explicit lower bound on the missed fraction. -/
noncomputable section
namespace MathLab.Fill
open Real

def active (x : ℝ) : ℝ := (8*x-1)^2 / (8*x*(8*x+1))

theorem active_lower {x : ℝ} (h : 4 ≤ x) : 1 - 1/x ≤ active x := by
  have hp : 0 < x := by linarith
  unfold active
  field_simp
  nlinarith

theorem star_cost {x t : ℝ} (hx : 4 ≤ x) (ht : 0 ≤ t)
    (h : t * active x / x ≤ log (1+2*x)) :
    t ≤ 4*x^2 := by
  have hp : 0 < x := by linarith
  have hr : 1/2 ≤ active x := le_trans (by field_simp; linarith) (active_lower hx)
  have he := (div_le_iff₀ hp).mp h
  have hi := log_le_sub_one_of_pos (by linarith : 0 < 1+2*x)
  nlinarith only [mul_le_mul_of_nonneg_right hi hp.le,
    mul_le_mul_of_nonneg_left hr ht, he]

theorem star_denom {x t : ℝ} (hx : 4 ≤ x) (ht : t ≤ 4*x^2) :
    x^4 ≤ (1+8/x) * active x * (x^4-t-x^3) := by
  have hp : 0 < x := by linarith
  have he : x^3 * (x-2) ≤ x^4-t-x^3 := by
    nlinarith only [ht, mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h₁ : x ≤ (1+8/x)*(1-1/x)*(x-2) := by
    field_simp
    nlinarith
  have h₂ : x ≤ (1+8/x)*active x*(x-2) := h₁.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (active_lower hx)
      (by positivity)) (by linarith))
  have hr : 0 ≤ active x := by unfold active; positivity
  calc
    _ ≤ (1+8/x)*active x*(x^3*(x-2)) := by
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ x^3)]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem star_exponent {x t L : ℝ} (hx : 4 ≤ x) (ht : 0 ≤ t)
    (h : t * active x / x ≤ L) (hl : L ≤ log (1+2*x)) :
    x^3 + t < x^4 ∧ t * (x^3 / (x^4-t-x^3)) ≤ (1+8/x)*L := by
  have hp : 0 < x := by linarith
  have hc := star_cost hx ht (h.trans hl)
  have hd := star_denom hx hc
  have h₁ : 0 < x^4-t-x^3 := by
    have hu := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^3)
    have hv := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    nlinarith only [hu, hv, hc, sq_pos_of_pos hp]
  refine ⟨by linarith, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+8/x))
  field_simp at hd ⊢
  linarith only [mul_le_mul_of_nonneg_left hd ht]

def starSurvival (x : ℝ) : ℝ := exp (-(8*(log (1+2*x)/x))) / (1+2*x)

theorem star_bound {N t : ℕ} (hN : 4 ≤ N)
    (ht : t * active N / N ≤ log (1+2*(N:ℝ))) :
    starSurvival N ≤ ((N^4-t).choose (N^3) : ℝ) / ((N^4).choose (N^3) : ℝ) := by
  have h₀ : (4:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h, he⟩ := star_exponent h₀ (Nat.cast_nonneg _) ht le_rfl
  have hp : N^3+t < N^4 := by exact_mod_cast h
  have hd := star_ratio hp
  push_cast at hd
  refine le_trans ?_ hd
  have hh : starSurvival N = exp (-((1+8/(N:ℝ))*log (1+2*N))) := by
    rw [starSurvival, show -((1+8/(N:ℝ))*log (1+2*N)) =
      -(8*(log (1+2*N)/(N:ℝ))) - log (1+2*N) by ring, exp_sub,
      exp_log (by positivity : 0 < 1+2*(N:ℝ))]
  rw [hh]
  exact exp_le_exp.mpr (neg_le_neg he)

end MathLab.Fill

