import MathLab.FrameMass

/-!
Restrict the source before sampling. The near-isometry error increases
by the relative codimension once, regardless of the number of draws.
The second moment does not increase.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]


theorem mass_adjoint (C : S →ₗ[ℂ] E) : mass C.adjoint = mass C := by
  rw [mass_alt C, mass, adjoint_adjoint]

theorem mass_project (C : S →ₗ[ℂ] E) (V : Submodule ℂ E) :
    mass (proj V ∘ₗ C) ≤ mass C := by
  rw [← mass_adjoint, adjoint_comp, proj_adj]
  exact (mass_restrict _ _).trans_eq (mass_adjoint C)

theorem mass_two_sides (B : S →ₗ[ℂ] E) (R : Submodule ℂ S) (A : Op) :
    mass ((B ∘ₗ proj R).adjoint ∘ₗ A ∘ₗ B ∘ₗ proj R) ≤ mass (B.adjoint ∘ₗ A ∘ₗ B) := by
  rw [adjoint_comp, proj_adj]
  let L := B.adjoint ∘ₗ A ∘ₗ B
  change mass (proj R ∘ₗ (L ∘ₗ proj R)) ≤ mass L
  exact (mass_project (L ∘ₗ proj R) R).trans (mass_restrict L R)

theorem restrict_lower {C : S →ₗ[ℂ] E} {ε γ : ℝ} (hC : LowerOnRestrictions C ε)
    (R : Submodule ℂ S)
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ γ * finrank ℂ S) :
    LowerOnRestrictions (C ∘ₗ proj R) (ε+γ) := by
  intro U
  have hd : finrank ℂ U + finrank ℂ R ≤ finrank ℂ S + finrank ℂ ↥(U ⊓ R) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq]
    exact Nat.add_le_add_right (Submodule.finrank_le _) _
  have hd' : (finrank ℂ U : ℝ) + finrank ℂ R ≤
      (finrank ℂ S : ℝ) + finrank ℂ ↥(U ⊓ R) := by exact_mod_cast hd
  have he : (((C ∘ₗ proj R) ∘ₗ proj U) ∘ₗ proj (U ⊓ R)) = C ∘ₗ proj (U ⊓ R) := by
    change C ∘ₗ (proj R * (proj U * proj (U ⊓ R))) = _
    rw [proj_sub inf_le_left, proj_sub inf_le_right]
  refine le_trans ?_ (mass_restrict _ (U ⊓ R))
  rw [he]
  linarith only [hd', hR, hC (U ⊓ R)]

theorem tr_le_target {X : Op} (hx : (1-X).IsPositive)
    {V : Submodule ℂ E} (h : LinearMap.range X ≤ V) :
    tr X ≤ finrank ℂ V := by
  have he : proj V * X = X := by
    apply LinearMap.ext
    intro x
    exact V.starProjection_eq_self_iff.mpr (h ⟨x, rfl⟩)
  have hp : (proj V).IsPositive := by
    have hh : ((proj V).adjoint * proj V).IsPositive := isPositive_adjoint_comp_self _
    rwa [proj_adj, proj_sq] at hh
  have hl := tr_pair hp hx
  rwa [mul_sub, mul_one, he, tr_sub, proj_trace, sub_nonneg] at hl

theorem lower_dimension {C : S →ₗ[ℂ] E} {ε : ℝ} (hC : LowerOnRestrictions C ε)
    {V : Submodule ℂ E} (h : LinearMap.range C ≤ V) :
    (1-ε) * finrank ℂ S ≤ finrank ℂ V := by
  obtain ⟨X, _, hx, _, hr, hl⟩ := clip_map hC
  exact hl.trans (tr_le_target hx (hr.trans h))

omit [FiniteDimensional ℂ E] in
theorem coimage (C : S →ₗ[ℂ] E) (R : Submodule ℂ S) :
    LinearMap.range (C ∘ₗ proj R) = R.map C := by
  have hr : LinearMap.range (proj R) = R := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact R.starProjection_apply_mem _
    · intro hx
      exact ⟨x, R.starProjection_eq_self_iff.mpr hx⟩
  rw [LinearMap.range_comp, hr]

end MathLab.Fill

