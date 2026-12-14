import MathLab.FrameGroup

/-! A logarithmic bound for spanning by translates under the two
hypotheses on B and its projection used in the second moment argument. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] {ρ : Γ →* Module.End ℂ E}

theorem average_compress {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) {P : Op} (hP : P.IsSymmetricProjection) (M : ι → S →ₗ[ℂ] E) :
    tr ((average p fun i => (P ∘ₗ M i) ∘ₗ (P ∘ₗ M i).adjoint)^2) ≤
      tr ((average p fun i => M i ∘ₗ (M i).adjoint)^2) := by
  let W := LinearMap.range P
  have he : P = proj W := by
    obtain ⟨_, h⟩ := P.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hP
    exact h
  have hj : P.adjoint = P := by rw [he, proj_adj]
  have hi (i : ι) : (P ∘ₗ M i) ∘ₗ (P ∘ₗ M i).adjoint =
      P * (M i ∘ₗ (M i).adjoint) * P := by
    rw [adjoint_comp, hj]
    rfl
  have hh : (average p fun i => (P ∘ₗ M i) ∘ₗ (P ∘ₗ M i).adjoint) =
      P * (average p fun i => M i ∘ₗ (M i).adjoint) * P := by
    simp only [hi, average, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [hh, he]
  exact tr_square_compress (average_pos hp (fun i => isPositive_self_comp_adjoint (M i))) W

variable [Fintype Γ]

/-- At most t distinct translates of the projected range cover the
displayed number of dimensions. The dimension D may equal the target
dimension or serve as a different scale in the moment bound. -/
theorem translates
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    {P : Op} (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    {B : S →ₗ[ℂ] E} {D ε δ : ℝ} {t : ℕ}
    (hD : 0 < D) (hn : 0 < (finrank ℂ S : ℝ))
    (hε : 0 ≤ ε) (hε' : 3 * ε ≤ 1) (hl : LowerOnRestrictions (P ∘ₗ B) ε)
    (hu : D * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*((1+ε)*(finrank ℂ S : ℝ)^2))
    (ht : (1 - min 1 ((finrank ℂ S : ℝ) / D)) ^ t ≤ δ) :
    ∃ s : Finset Γ, s.card ≤ t ∧
      (1 - 3*ε)*(1-δ)*D ≤ (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  have he : ∑ i : Γ, uniform i * ε ≤ ε := by
    rw [← Finset.sum_mul, uniform_sum, one_mul]
  have hi (s : Γ) : LowerOnRestrictions (P ∘ₗ ρ s ∘ₗ B) ε := by
    intro U
    change _ ≤ mass ((P * ρ s) ∘ₗ B ∘ₗ proj U)
    rw [(hcomm s).eq]
    change _ ≤ mass (ρ s ∘ₗ (P ∘ₗ B) ∘ₗ proj U)
    rw [mass_translate hρ]
    exact hl U
  refine maps_subset uniform_pos uniform_sum hD hn hε hε' he hi ?_ ht
  have hc := average_compress uniform uniform_pos hP (fun i => ρ i ∘ₗ B)
  refine (mul_le_mul_of_nonneg_left hc hD.le).trans ?_
  rw [orbit_average hρ, mul_left_comm, inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card Γ : ℝ))]
  exact hu

end MathLab.Fill

