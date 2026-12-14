import MathLab.FrameGapLimit
import MathLab.FrameUnrounded
import MathLab.FrameCellChoice
import MathLab.FrameCellLimit
import MathLab.FramePriceCut

/-! Consequences for the original tolerances. The hypotheses here use
the dimension of the whole source and price every selected copy at that size. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Γ →* Module.End ℂ E}
variable {a c m r : ℝ} {P : Module.End ℂ E} {B : S →ₗ[ℂ] E}

open Stars.Two Real Filter

theorem raw_exact
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    {b : ℝ} (hb : 2 ≤ b) (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (b^8)⁻¹ * finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (5/b^4))
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*((1+9/b^4)*(finrank ℂ S : ℝ)^2))
    {L : ℝ} (hL : 2 ≤ L) :
    ∃ s : Finset Γ,
      (s.card : ℝ) * finrank ℂ S ≤ finrank ℂ (LinearMap.range P) * L ∧
      (1-gap b L) * finrank ℂ (LinearMap.range P) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  have H := raw_bounds hb
  have h₁ : 1 ≤ L * baseA b := by nlinarith only [H.full,hL]
  have h₂ : 2 ≤ L * baseC b / baseR b := by
    refine hL.trans ((le_div_iff₀ H.fraction).mpr ?_)
    exact mul_le_mul_of_nonneg_left H.speed (by linarith)
  have he : baseA b - baseC b = (b^8)⁻¹ := by
    rw [baseC,sub_sub_cancel,inv_pow, ← pow_mul]
  rw [← he] at hR
  rw [div_eq_mul_inv] at hl hu
  rw [← show 1-baseA b = 5*(b^4)⁻¹ by unfold baseA; ring] at hl
  obtain ⟨s,hs,hcov⟩ := enough_budget hρ hP hcomm H.input H.input' H.ceiling.le
    R hD hn hR hl hu h₁ h₂
  refine ⟨s,hs,?_⟩
  rw [gap,loss,sub_sub_cancel,mul_right_comm (baseR b)]
  exact hcov

theorem single_barrier {K : ℝ} (hk : K < 75/4) :
    ∀ᶠ b : ℝ in atTop, costly (baseA b) (baseC b) (baseM b) (log (1+2*b^2))
      (1-(1/(2*b^2)+K/b^4)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),limit_single.eventually_const_lt hk] with b hb h
  apply gap_failure hb (by linarith only [log_threshold hb])
  have hp : 0 < b := by linarith
  have hh : K/b^4 < gap b (log (1+2*b^2)) - 1/(2*b^2) := by
    rw [div_lt_iff₀ (by positivity : 0 < b^4),mul_comm]
    exact h
  linarith only [hh]

theorem double_barrier {K : ℝ} (hk : K < 77/4) :
    ∀ᶠ b : ℝ in atTop, costly (baseA b) (baseC b) (baseM b) (2*log (1+2*b^2))
      (1-K/b^4) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),limit_double.eventually_const_lt hk] with b hb h
  apply gap_failure hb (by linarith only [log_threshold hb])
  have hp : 0 < b := by linarith
  rw [div_lt_iff₀ (by positivity : 0 < b^4),mul_comm (gap _ _)]
  exact h

end MathLab.Fill
