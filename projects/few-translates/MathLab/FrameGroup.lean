import MathLab.FrameMaps

/-!
For translates, the pairwise second moment reduces to one average.
The two samples have uniformly distributed relative position.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] {ρ : Γ →* Module.End ℂ E}

theorem adjoint_orbit
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) (s : Γ) :
    (ρ s).adjoint = ρ s⁻¹ := by
  have he : (ρ s).adjoint * ρ s = 1 := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [Module.End.mul_apply, adjoint_inner_left, hρ, Module.End.one_apply]
  calc
    _ = (ρ s).adjoint * (ρ s * ρ s⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = _ := by rw [← mul_assoc, he, one_mul]

theorem mass_translate
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (s : Γ) (C : S →ₗ[ℂ] E) : mass (ρ s ∘ₗ C) = mass C := by
  rw [mass_alt, mass_alt, adjoint_comp, adjoint_orbit hρ]
  have he : ρ s⁻¹ * ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  change tr (C.adjoint ∘ₗ (ρ s⁻¹ * ρ s) ∘ₗ C) = _
  rw [he]
  rfl

theorem pair_mass (M N : S →ₗ[ℂ] E) :
    tr ((M ∘ₗ M.adjoint) * (N ∘ₗ N.adjoint)) = mass (M.adjoint ∘ₗ N) := by
  rw [mass, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  change tr (M ∘ₗ (M.adjoint ∘ₗ N ∘ₗ N.adjoint)) = _
  rw [tr, LinearMap.trace_comp_comm']
  rfl

theorem orbit_pair
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (s t : Γ) (B : S →ₗ[ℂ] E) :
    mass ((ρ s ∘ₗ B).adjoint ∘ₗ ρ t ∘ₗ B) = mass (B.adjoint ∘ₗ ρ (s⁻¹*t) ∘ₗ B) := by
  rw [adjoint_comp, adjoint_orbit hρ, map_mul]
  rfl

theorem average_pair {ι : Type*} [Fintype ι] (p : ι → ℝ) (M : ι → S →ₗ[ℂ] E) :
    tr ((average p fun i => M i ∘ₗ (M i).adjoint)^2) =
      ∑ i, p i * ∑ j, p j * mass ((M i).adjoint ∘ₗ M j) := by
  rw [sq, average, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, tr_sum, tr_smul, pair_mass, mul_left_comm]

variable [Fintype Γ]

def uniform (_s : Γ) : ℝ := (Fintype.card Γ : ℝ)⁻¹

theorem uniform_pos (s : Γ) : 0 ≤ uniform s := by unfold uniform; positivity

theorem uniform_sum : ∑ s : Γ, uniform s = 1 := by
  have h : (Fintype.card Γ : ℝ) ≠ 0 := by positivity
  simp [uniform, h]

theorem orbit_average
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (B : S →ₗ[ℂ] E) :
    tr ((average uniform fun s => (ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint)^2) =
      (Fintype.card Γ : ℝ)⁻¹ * ∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B) := by
  rw [average_pair uniform (fun s => ρ s ∘ₗ B)]
  have he (s : Γ) :
      ∑ t : Γ, uniform t * mass ((ρ s ∘ₗ B).adjoint ∘ₗ ρ t ∘ₗ B) =
      (Fintype.card Γ : ℝ)⁻¹ * ∑ t : Γ, mass (B.adjoint ∘ₗ ρ t ∘ₗ B) := by
    simp only [orbit_pair hρ, uniform, ← Finset.mul_sum]
    exact congrArg ((Fintype.card Γ : ℝ)⁻¹ * ·)
      (Equiv.sum_comp (Equiv.mulLeft s⁻¹) (fun t => mass (B.adjoint ∘ₗ ρ t ∘ₗ B)))
  simp only [he, ← Finset.sum_mul, uniform_sum, one_mul]

end MathLab.Fill

