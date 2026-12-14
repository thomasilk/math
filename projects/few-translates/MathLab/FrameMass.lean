import MathLab.FrameCut

/-!
The mass of a linear map is its squared Hilbert-Schmidt norm.
A lower bound on every restriction controls the sum of clipped
squared singular values without a bound on the operator norm.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]


/-- The squared Hilbert-Schmidt norm, written in trace form. -/
def mass (C : S →ₗ[ℂ] E) : ℝ := tr (C ∘ₗ C.adjoint)

theorem mass_alt (C : S →ₗ[ℂ] E) : mass C = tr (C.adjoint ∘ₗ C) := by
  rw [mass, tr, LinearMap.trace_comp_comm']
  rfl

theorem compl_adj (V : Submodule ℂ E) : (1 - proj V).adjoint = 1 - proj V := by
  rw [map_sub, proj_adj, LinearMap.adjoint_one]

theorem compl_pos (V : Submodule ℂ E) : (1 - proj V).IsPositive := by
  have he : ((1 - proj V).adjoint * (1 - proj V)).IsPositive :=
    LinearMap.isPositive_adjoint_comp_self _
  rwa [compl_adj, sub_mul, one_mul, mul_sub, mul_one, proj_sq, sub_self, sub_zero] at he

theorem mass_restrict (C : S →ₗ[ℂ] E) (U : Submodule ℂ S) :
    mass (C ∘ₗ proj U) ≤ mass C := by
  have he : 0 ≤ tr ((C.adjoint ∘ₗ C) * (1-proj U)) :=
    tr_pair (LinearMap.isPositive_adjoint_comp_self C) (compl_pos U)
  rw [mul_sub, mul_one, tr_sub, sub_nonneg] at he
  rw [mass_alt, mass_alt, LinearMap.adjoint_comp, proj_adj]
  change tr (proj U * (C.adjoint ∘ₗ C) * proj U) ≤ _
  rwa [tr_cycle, proj_sq, tr_comm]

theorem mass_compress (C : S →ₗ[ℂ] E) {Q : Op} (hQ : Q.adjoint = Q) :
    mass (Q ∘ₗ C) = tr (Q * (C ∘ₗ C.adjoint) * Q) := by
  rw [mass, LinearMap.adjoint_comp, hQ]
  rfl

/-- On every source subspace, the loss from isometry in squared
Hilbert-Schmidt norm is at most ε times the whole source dimension. -/
def LowerOnRestrictions (C : S →ₗ[ℂ] E) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℂ S, (finrank ℂ U : ℝ) - ε * finrank ℂ S ≤ mass (C ∘ₗ proj U)

theorem cut_lower {C : S →ₗ[ℂ] E} {ε : ℝ} (hC : LowerOnRestrictions C ε)
    (H : Submodule ℂ E) :
    (1-ε) * finrank ℂ S ≤ tr (proj H + (1-proj H) * (C ∘ₗ C.adjoint) * (1-proj H)) := by
  let L : S →ₗ[ℂ] E := proj H ∘ₗ C
  let U := LinearMap.ker L
  have hr : LinearMap.range L ≤ H := by
    rintro _ ⟨x, rfl⟩
    exact H.starProjection_apply_mem _
  have hd : finrank ℂ S ≤ finrank ℂ H + finrank ℂ U :=
    (L.finrank_range_add_finrank_ker).symm.le.trans
      (Nat.add_le_add_right (Submodule.finrank_mono hr) _)
  have hd' : (finrank ℂ S : ℝ) ≤ finrank ℂ H + (finrank ℂ U : ℝ) := by exact_mod_cast hd
  have he : ((1-proj H) ∘ₗ C) ∘ₗ proj U = C ∘ₗ proj U := by
    apply LinearMap.ext
    intro x
    have hz : (proj H) (C (proj U x)) = 0 := U.starProjection_apply_mem x
    rw [comp_apply, comp_apply, LinearMap.sub_apply, Module.End.one_apply, hz, sub_zero, comp_apply]
  have hl := mass_restrict ((1-proj H) ∘ₗ C) U
  rw [he, mass_compress C (compl_adj H)] at hl
  rw [tr_add, proj_trace]
  linarith only [hd', (hC U).trans hl]

theorem clip_map {C : S →ₗ[ℂ] E} {ε : ℝ} (hC : LowerOnRestrictions C ε) :
    ∃ (X : Op), X.IsPositive ∧ (1-X).IsPositive ∧ ((C ∘ₗ C.adjoint)-X).IsPositive ∧
      LinearMap.range X ≤ LinearMap.range C ∧ (1-ε) * finrank ℂ S ≤ tr X := by
  obtain ⟨X, H, hp, hq, hr, hl, he⟩ := clip_positive (isPositive_self_comp_adjoint C)
  exact ⟨X, hp, hq, hr, hl.trans (LinearMap.range_comp_le_range _ _), he.symm ▸ cut_lower hC H⟩

end MathLab.Fill

