import MathLab.FrameOrbit
import MathLab.FrameSource
import MathLab.FrameError

/-!
The quantitative finite-dimensional step, with a possibly restricted
source. Here the two parameters b and D play the roles of the small
weight and the target dimension in the automorphic application.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] {ρ : Γ →* Module.End ℂ E}

variable [Fintype Γ]

/-- At these tolerances, a total input dimension at most
D log (1 + 2 b²) suffices to fill at least a fraction 1 - 7/(8b²) of
the target, even using only the allowed part R of the source. -/
theorem fill
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    {P : Op} (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    {B : S →ₗ[ℂ] E} {b : ℝ} (hb : 2 ≤ b) (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (b^8)⁻¹ * finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (8*b^2)⁻¹)
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*((1+(8*b^2)⁻¹)*(finrank ℂ S : ℝ)^2)) :
    ∃ s : Finset Γ,
      (s.card : ℝ) * finrank ℂ S ≤ finrank ℂ (LinearMap.range P) * Real.log (1+2*b^2) ∧
      (1 - 7/(8*b^2)) * finrank ℂ (LinearMap.range P) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  let D : ℝ := finrank ℂ (LinearMap.range P)
  let ε := (8*b^2)⁻¹ + (b^8)⁻¹
  let C := B ∘ₗ proj R
  have hp : 0 < b := by linarith
  have hn' := lower_dimension hl (LinearMap.range_comp_le_range B P)
  obtain ⟨t, h₁, h₂⟩ := budget hb hD hn hn'
  have hl' : LowerOnRestrictions (P ∘ₗ C) ε := restrict_lower hl R hR
  have hu' : D * (∑ s : Γ, mass (C.adjoint ∘ₗ ρ s ∘ₗ C)) ≤
      (Fintype.card Γ : ℝ)*((1+ε)*(finrank ℂ S : ℝ)^2) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun i _ => mass_two_sides B R (ρ i))) hD.le) (hu.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact add_le_add_right (le_add_of_nonneg_right (by positivity)) _
  obtain ⟨herr, hfrac⟩ := error_bound hb
  obtain ⟨s, hs, hcov⟩ := translates hρ hP hcomm hD hn
    (by positivity) herr (B := C) hl' hu' h₂
  refine ⟨s, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hn.le).trans h₁, ?_⟩
  have he (i : Γ) : LinearMap.range (P ∘ₗ ρ i ∘ₗ C) = R.map (P ∘ₗ ρ i ∘ₗ B) :=
    coimage (P ∘ₗ ρ i ∘ₗ B) R
  rw [← show (⨆ i ∈ s, LinearMap.range (P ∘ₗ ρ i ∘ₗ C)) =
    (⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) from iSup_congr (fun i => iSup_congr (fun _ => he i))]
  exact (mul_le_mul_of_nonneg_right hfrac hD.le).trans hcov

end MathLab.Fill

