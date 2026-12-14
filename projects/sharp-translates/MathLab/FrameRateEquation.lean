import MathLab.FrameUnroundedSharp

/-! The smaller root captures both the endpoint and the interior problem.
State the cutoff by the existence of genuine finite counterexamples. -/
noncomputable section
namespace MathLab.Fill
open Real

open Stars.Two Module
variable {a c m L : ℝ}

theorem rate_equation (hc : 0 < c) (hle : c ≤ a) (hm : a^2 ≤ m) :
    let r := rate a c m
    0 < r ∧ r ≤ 1 ∧ r*a ≤ c ∧ r*(1-r)*(m-a^2) = (c-r*a)^2 := by
  rcases hm.eq_or_lt with he|hl
  · have ha := hc.trans_le hle
    rw [← he,flat_rate hc hle]
    exact ⟨div_pos hc ha, (div_le_one ha).mpr hle, (div_mul_cancel₀ _ ha.ne').le,
      by rw [div_mul_cancel₀ _ ha.ne'];ring⟩
  obtain ⟨H,he⟩ := sharp_rate hc hle hl
  exact ⟨H.fraction,H.proper.le,H.slope.le,he⟩

theorem sufficient_not_costly (hc : 0 < c) (hle : c ≤ a) (hm : a^2 ≤ m)
    (ha : 1 ≤ L*a) (hb : 2 ≤ L*c/rate a c m) :
    ¬costly a c m L (rate a c m * (1-exp (-(L*c/rate a c m)))) := by
  rintro ⟨G,S,E,iG,iF,iC,iS,jS,fS,iE,jE,fE,ρ,P,B,R,hρ,hP,hC,hD,hn,hR,hl,hu,hs⟩
  obtain ⟨s,hcost,hfill⟩ := enough_budget hρ hP hC hc hle hm R hD hn hR hl hu ha hb
  rw [mul_right_comm _ (finrank ℂ (LinearMap.range P) : ℝ)] at hfill
  exact (not_lt.mpr hfill) (hs s hcost)

theorem exact_threshold (hc : 0 < c) (hle : c ≤ a) (ha : a ≤ 1) (hm : a^2 ≤ m) (hL : 0 < L) :
    let r := rate a c m
    (¬costly a c m L (r * (1-exp (-(L*c/r))))) ↔ 1 ≤ L*a ∧ 2 ≤ L*c/r := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    apply not_payable hc hle ha hm hL.le
    apply threshold_fails hc (rate_pos hc hle hm) hL
    exact or_iff_not_imp_left.mpr fun h₁ => h (not_lt.mp h₁)
  · rintro ⟨h₁,h₂⟩
    exact sufficient_not_costly hc hle hm h₁ h₂

end MathLab.Fill
