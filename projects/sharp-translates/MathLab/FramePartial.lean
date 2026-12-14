import MathLab.FrameScaled

/-! A partial isometry with prescribed initial and final dimensions. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def partialMap (S U : Submodule ℂ E) : S →ₗ[ℂ] E := proj U ∘ₗ S.subtype

theorem partial_output {S U : Submodule ℂ E} (h : U ≤ S) :
    partialMap S U ∘ₗ (partialMap S U).adjoint = proj U := by
  rw [partialMap, adjoint_comp, proj_adj, subtype_adj]
  change proj U * proj S * proj U = proj U
  rw [proj_sub' h, proj_sq]

theorem partial_small (S U : Submodule ℂ E) :
    (1 - (partialMap S U).adjoint ∘ₗ partialMap S U).IsPositive := by
  have he : S.subtype.adjoint ∘ₗ S.subtype = 1 := by
    rw [subtype_adj]
    apply LinearMap.ext
    intro x
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hh := (compl_pos U).conj_adjoint S.subtype.adjoint
  rw [adjoint_adjoint, sub_comp, comp_sub] at hh
  rw [partialMap, adjoint_comp, proj_adj]
  change (1 - S.subtype.adjoint ∘ₗ (proj U * proj U) ∘ₗ S.subtype).IsPositive
  rw [proj_sq, ← he]
  exact hh

theorem partial_near {S U : Submodule ℂ E} (h : U ≤ S) {a : ℝ}
    (hn : a * (finrank ℂ S : ℝ) ≤ finrank ℂ U) :
    LowerOnRestrictions (partialMap S U) (1-a) := by
  intro V
  have hh := tr_pair (compl_pos V) (partial_small S U)
  rw [sub_mul, one_mul, mul_sub, mul_one, tr_sub, tr_sub, tr_sub, tr_one, proj_trace,
    ← mass_alt, mass, partial_output h, proj_trace] at hh
  rw [mass_alt, adjoint_comp, proj_adj]
  let B := partialMap S U
  change _ ≤ tr (proj V * (B.adjoint ∘ₗ B) * proj V)
  rw [tr_cycle, proj_sq]
  unfold B
  linarith only [hn,hh]

theorem partial_post (S : Submodule ℂ E) {U W : Submodule ℂ E} (h : U ≤ W) :
    proj W ∘ₗ partialMap S U = partialMap S U := by
  change (proj W * proj U) ∘ₗ S.subtype = _
  rw [proj_sub h]
  rfl

end MathLab.Fill.Stars
