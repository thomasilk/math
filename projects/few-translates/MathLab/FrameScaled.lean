import MathLab.FrameCoordinates

/-! Scale a subspace inclusion so it loses the prescribed fraction
of squared norm in every direction of the source. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def inject (V : Submodule ℂ E) (ε : ℝ) : V →ₗ[ℂ] E := Real.sqrt (1-ε) • V.subtype

theorem subtype_adj (V : Submodule ℂ E) :
    V.subtype.adjoint = V.orthogonalProjectionOnto.toLinearMap := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  change V.subtypeL.toLinearMap.adjoint = _
  rw [ContinuousLinearMap.adjoint_toLinearMap, Submodule.adjoint_subtypeL]

theorem inject_adj (V : Submodule ℂ E) (ε : ℝ) :
    (inject V ε).adjoint = Real.sqrt (1-ε) • V.subtype.adjoint := by
  rw [inject, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smulₛₗ,
    RCLike.real_smul_eq_coe_smul (K := ℂ), starRingEnd_apply, RCLike.star_def,
    RCLike.conj_ofReal]

theorem output (V : Submodule ℂ E) {ε : ℝ} (he : ε ≤ 1) :
    inject V ε ∘ₗ (inject V ε).adjoint = (1-ε) • proj V := by
  rw [inject_adj, inject, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    Real.mul_self_sqrt (sub_nonneg.mpr he), subtype_adj]
  rfl

theorem input (V : Submodule ℂ E) {ε : ℝ} (he : ε ≤ 1) :
    (inject V ε).adjoint ∘ₗ inject V ε = (1-ε) • (1 : Module.End ℂ V) := by
  rw [inject_adj, inject, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    Real.mul_self_sqrt (sub_nonneg.mpr he), subtype_adj]
  congr 1
  apply LinearMap.ext
  intro x
  exact V.orthogonalProjectionOnto_mem_subspace_eq_self x

theorem near_inject (V : Submodule ℂ E) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) :
    LowerOnRestrictions (inject V ε) ε := by
  intro U
  rw [mass_alt, adjoint_comp, proj_adj]
  change _ ≤ tr (proj U * ((inject V ε).adjoint ∘ₗ inject V ε) * proj U)
  rw [input V he', mul_smul_comm, mul_one, smul_mul_assoc, proj_sq, tr_smul, proj_trace]
  have h : (finrank ℂ U : ℝ) ≤ finrank ℂ V := by exact_mod_cast U.finrank_le
  linarith only [mul_le_mul_of_nonneg_left h he]

omit [FiniteDimensional ℂ E] in
theorem inject_range (V : Submodule ℂ E) (ε : ℝ) :
    LinearMap.range (inject V ε) ≤ V := by
  rintro _ ⟨x, rfl⟩
  exact V.smul_of_tower_mem _ x.property

end MathLab.Fill.Stars

