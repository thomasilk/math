import MathLab.FrameBudgetCells

/-! An exact budget theorem without a size restriction on L. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Γ →* Module.End ℂ E}
variable {a c m r : ℝ} {P : Module.End ℂ E} {B : S →ₗ[ℂ] E}

theorem enough_at_any_budget
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    (hc : 0 < c) (hle : c ≤ a) (hm : a^2 ≤ m)
    (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (1-a))
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*(m*(finrank ℂ S : ℝ)^2))
    {L w : ℝ} (hL : 0 ≤ L) (hw : payable a c (rate a c m) L w) :
    ∃ s : Finset Γ,
      (s.card : ℝ) * finrank ℂ S ≤ finrank ℂ (LinearMap.range P) * L ∧
      w*finrank ℂ (LinearMap.range P) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  let D : ℝ := finrank ℂ (LinearMap.range P)
  let n : ℝ := finrank ℂ S
  let p := n/D
  have hp : 0 < p := div_pos hn hD
  have he : n = p*D := (div_mul_cancel₀ _ hD.ne').symm
  have hpa : a*p ≤ 1 := by
    have hh := lower_dimension hl (LinearMap.range_comp_le_range B P)
    unfold p
    rw [← mul_div_assoc,div_le_one hD]
    rwa [sub_sub_cancel] at hh
  obtain ⟨t,ht,ht'⟩ := enough_at_price (hc.trans_le hle) hc (rate_pos hc hle hm)
    hp hpa hL hw
  obtain ⟨s,hs,hcov⟩ := enough_copies hρ hP hcomm hc hle hm R hD hn hR hl hu t
  refine ⟨s, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hn.le).trans ?_, ?_⟩
  · change (t:ℝ)*n ≤ D*L
    rw [he,← mul_assoc,mul_comm D]
    exact mul_le_mul_of_nonneg_right ht hD.le
  · refine le_trans ?_ hcov
    rw [guaranteed_normal (p := p) hD he]
    exact mul_le_mul_of_nonneg_right ht' hD.le

end MathLab.Fill
