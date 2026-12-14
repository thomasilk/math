import MathLab.FrameAverage

/-! Spectral cutoffs for the eigenvalues of a positive operator. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →ₗ[ℂ] E

open InnerProductSpace

variable {ι : Type*} [Fintype ι]

def diagonal (V : OrthonormalBasis ι ℂ E) (x : ι → ℝ) : Op :=
  ∑ i, x i • (rankOne ℂ (V i) (V i)).toLinearMap

theorem diagonal_pos (V : OrthonormalBasis ι ℂ E) {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) :
    (diagonal V x).IsPositive :=
  isPositive_sum _ fun i _ =>
    real_pos_smul ((isPositive_rankOne_self (𝕜 := ℂ) (V i)).toLinearMap) (h i)

theorem diagonal_apply (V : OrthonormalBasis ι ℂ E) (x : ι → ℝ) (i : ι) :
    (diagonal V x) (V i) = (x i : ℂ) • V i := by
  classical
  rw [diagonal, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_self_eq_norm_sq_to_K, V.norm_eq_one, RCLike.ofReal_one, one_pow, one_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  · intro j _ hji
    simp [rankOne_apply, V.orthonormal.inner_eq_zero hji]
  · simp

theorem diagonal_ext (V : OrthonormalBasis ι ℂ E) {X : Op} {x : ι → ℝ}
    (h : ∀ i, X (V i) = (x i : ℂ) • V i) : X = diagonal V x := by
  apply V.toBasis.ext
  intro i
  exact (h i).trans (diagonal_apply V x i).symm

theorem diagonal_sub (V : OrthonormalBasis ι ℂ E) (x y : ι → ℝ) :
    diagonal V x - diagonal V y = diagonal V (fun i => x i - y i) := by
  simp only [diagonal, sub_smul, Finset.sum_sub_distrib]

theorem diagonal_one (V : OrthonormalBasis ι ℂ E) : (1 : Op) = diagonal V (fun _ => 1) :=
  diagonal_ext V fun i => by simp

theorem diagonal_proj [FiniteDimensional ℂ E] (V : OrthonormalBasis ι ℂ E)
    {x : ι → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    ∃ U : Submodule ℂ E, proj U = diagonal V x := by
  have he : IsIdempotentElem (diagonal V x) := by
    change diagonal V x * diagonal V x = diagonal V x
    apply diagonal_ext
    intro i
    rw [Module.End.mul_apply, diagonal_apply, map_smul, diagonal_apply]
    rcases hx i with h|h <;> simp [h]
  have hp := diagonal_pos V (x := x) (fun i => by rcases hx i with h|h <;> simp [h])
  have hs := (LinearMap.isSymmetricProjection_iff _).mpr ⟨he, hp.isSymmetric⟩
  obtain ⟨_, hu⟩ := (diagonal V x).isSymmetricProjection_iff_eq_coe_starProjection_range.mp hs
  exact ⟨_, hu.symm⟩

end MathLab.Fill

