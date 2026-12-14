import MathLab.FrameCompression

/-!
For a positive contraction X the new missed subspace is V ∩ ker X.
The compression of 1 - X to V dominates the orthogonal projection
onto this intersection, even for measurement operators that are not
themselves orthogonal projections.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

theorem proj_sub' {V W : Submodule ℂ E} (h : W ≤ V) : proj W * proj V = proj W := by
  have he := congrArg LinearMap.adjoint (proj_sub h)
  rwa [adj_mul, proj_adj, proj_adj] at he

theorem proj_ker {V : Submodule ℂ E} {X : Op} (h : V ≤ LinearMap.ker X) :
    X * proj V = 0 := by
  apply LinearMap.ext
  intro x
  exact h (V.starProjection_apply_mem x)

theorem projection_diff (V : Submodule ℂ E) {X : Op} (hX : (1-X).IsPositive) :
    (proj V * (1-X) * proj V - proj (V ⊓ LinearMap.ker X)).IsPositive := by
  let W := V ⊓ LinearMap.ker X
  have h : W ≤ V := inf_le_left
  have hw : (1-X) * proj W = proj W := by
    rw [sub_mul, one_mul, proj_ker (show W ≤ LinearMap.ker X from inf_le_right), sub_zero]
  have hw' := congrArg LinearMap.adjoint hw
  rw [adj_mul, proj_adj, hX.adjoint_eq] at hw'
  have he : ((proj V - proj W) * (1-X) * (proj V - proj W).adjoint).IsPositive :=
    hX.conj_adjoint (proj V - proj W)
  rw [map_sub, proj_adj, proj_adj, sub_mul, hw', mul_sub, sub_mul, sub_mul,
    proj_sub' h, mul_assoc (proj V) (1-X) (proj W), hw, proj_sub h, proj_sq,
    sub_self, sub_zero] at he
  exact he

theorem step_bound (V : Submodule ℂ E) {X B : Op} (hX : (1-X).IsPositive)
    (hB : B.IsPositive) (t : ℕ) :
    tr (proj (V ⊓ LinearMap.ker X) * B ^ t) ≤ tr (proj V * (1-X) * proj V * B ^ t) := by
  have h := tr_pair (projection_diff V hX) (pos_pow hB t)
  rwa [sub_mul, tr_sub, sub_nonneg] at h

theorem tr_proj_top (X : Op) : tr (proj (⊤ : Submodule ℂ E) * X) = tr X := by
  have h : proj (⊤ : Submodule ℂ E) = 1 := by
    apply LinearMap.ext
    intro x
    exact (⊤ : Submodule ℂ E).starProjection_eq_self_iff.mpr (Submodule.mem_top)
  rw [h, one_mul]

end MathLab.Fill
