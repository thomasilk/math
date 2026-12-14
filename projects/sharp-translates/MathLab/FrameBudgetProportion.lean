import MathLab.FrameGroupProportion
import MathLab.FrameFlexibleBudget

/-! A continuous guarantee for a whole-number choice of translates. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Γ →* Module.End ℂ E}
variable {a c m r : ℝ} {P : Module.End ℂ E} {B : S →ₗ[ℂ] E}

theorem many_cost
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    (H : AdmissibleRate a c m r) (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (1-a))
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*(m*(finrank ℂ S : ℝ)^2))
    {L : ℝ} (ha : 1 ≤ L*a) (hb : 2 ≤ L*c/r) :
    ∃ s : Finset Γ,
      (s.card : ℝ) * finrank ℂ S ≤ finrank ℂ (LinearMap.range P) * L ∧
      (r*finrank ℂ (LinearMap.range P)) * (1-Real.exp (-(L*c/r))) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  let D : ℝ := finrank ℂ (LinearMap.range P)
  let n : ℝ := finrank ℂ S
  have ha' := H.positive.trans_le H.le
  have hn' : a*n ≤ D := by
    have hh := lower_dimension hl (LinearMap.range_comp_le_range B P)
    rwa [sub_sub_cancel] at hh
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left (zero_le_one.trans ha) ha'
  have hnL : n ≤ D*L := by
    calc
      n ≤ L*a*n := le_mul_of_one_le_left hn.le ha
      _ = a*n*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn' hL
  obtain ⟨t,ht,he⟩ := scale_budget hD hn H.positive H.fraction hnL hb
  have hz : 0 < r * D := mul_pos H.fraction hD
  have hm : r*D*min 1 (c*n/(r*D)) ≤ c*n :=
    (mul_le_mul_of_nonneg_left (min_le_right ..) hz.le).trans (mul_div_cancel₀ _ hz.ne').le
  obtain ⟨s,hs,hcov⟩ := group_proportion hρ hP hcomm H R hD hn hR hl hu hz.le
    (le_max_left ..) (min_le_left ..) hm t
  exact ⟨s,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hn.le).trans ht,
    (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) hz.le).trans hcov⟩

end MathLab.Fill
