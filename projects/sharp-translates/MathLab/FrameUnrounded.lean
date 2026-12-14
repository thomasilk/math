import MathLab.FrameBudgetProportion
import MathLab.FrameRateSimple

/-! The two unrounded tolerances lead to a fourth-power error term. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Γ →* Module.End ℂ E}
variable {a c m r : ℝ} {P : Module.End ℂ E} {B : S →ₗ[ℂ] E}

open Real

theorem raw_cost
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
      (1-19/b^4-exp (-L)) * finrank ℂ (LinearMap.range P) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  let x := (b^4)⁻¹
  let a := 1-5*x
  let c := a-x^2
  let r := c^2/(1+9*x)
  have hp : 0 < b := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/16 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 4
    norm_num at hh
    exact (inv_le_inv₀ (by positivity) (by norm_num : (0:ℝ) < 16)).mpr hh |>.trans_eq
      (one_div _).symm
  obtain ⟨H,ha,hc,hr⟩ := raw_rate hx hx'
  have hr' : 0 < r := H.fraction
  have he : a-c = (b^8)⁻¹ := by
    unfold c
    rw [sub_sub_cancel]
    unfold x
    rw [inv_pow, ← pow_mul]
  rw [← he] at hR
  rw [div_eq_mul_inv] at hl hu
  rw [← show 1-a = 5*(b^4)⁻¹ by unfold a x; ring] at hl
  have hLe : L ≤ L*c/r := (le_div_iff₀ hr').mpr (mul_le_mul_of_nonneg_left hc (by linarith))
  obtain ⟨s,hcost,hfill⟩ := many_cost hρ hP hcomm H R hD hn hR hl hu
    (by nlinarith only [ha,hL]) (hL.trans hLe)
  refine ⟨s,hcost,le_trans ?_ hfill⟩
  have hf : r*exp (-(L*c/r)) ≤ exp (-L) :=
    (mul_le_of_le_one_left (exp_pos _).le H.proper.le).trans (exp_le_exp.mpr (neg_le_neg hLe))
  have hg : 1-19/b^4-exp (-L) ≤ r*(1-exp (-(L*c/r))) := by
    rw [div_eq_mul_inv]
    change 1-19*x-exp (-L) ≤ _
    change 1-19*x ≤ r at hr
    linarith only [hf,hr]
  rw [mul_right_comm _ (finrank ℂ (LinearMap.range P) : ℝ)]
  exact mul_le_mul_of_nonneg_right hg hD.le

theorem raw_double
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    {b : ℝ} (hb : 2 ≤ b) (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (b^8)⁻¹ * finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (5/b^4))
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*((1+9/b^4)*(finrank ℂ S : ℝ)^2)) :
    ∃ s : Finset Γ,
      (s.card : ℝ) * finrank ℂ S ≤ finrank ℂ (LinearMap.range P) * (2*log (1+2*b^2)) ∧
      (1-77/(4*b^4)) * finrank ℂ (LinearMap.range P) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  obtain ⟨s,hcost,hfill⟩ := raw_cost hρ hP hcomm hb R hD hn hR hl hu
    (show 2 ≤ 2*log (1+2*b^2) by linarith only [log_threshold hb])
  refine ⟨s,hcost,(mul_le_mul_of_nonneg_right ?_ hD.le).trans hfill⟩
  have hp : 0 < b := by linarith
  have h : exp (-(2*log (1+2*b^2))) ≤ (4*b^4)⁻¹ := by
    rw [exp_neg,two_mul,exp_add,exp_log (by positivity)]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg b])
  have he : 77/(4*b^4) = 19/b^4 + (4*b^4)⁻¹ := by field_simp; ring
  linarith only [he,h]

end MathLab.Fill
