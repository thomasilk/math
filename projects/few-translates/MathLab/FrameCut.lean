import MathLab.FrameDiagonal

/-!
Clip the eigenvalues at one. With H the high eigenspace and Q its
orthogonal complement projector, the result is P_H + Q Y Q. Its range
is contained in that of Y, and it lies below both Y and the identity.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

theorem clip_positive {Y : Op} (hY : Y.IsPositive) :
    ∃ (X : Op) (H : Submodule ℂ E), X.IsPositive ∧ (1-X).IsPositive ∧
      (Y-X).IsPositive ∧ LinearMap.range X ≤ LinearMap.range Y ∧
      X = proj H + (1-proj H) * Y * (1-proj H) := by
  let V := hY.isSymmetric.eigenvectorBasis rfl
  let y := hY.isSymmetric.eigenvalues rfl
  have he (i) : Y (V i) = (y i : ℂ) • V i := hY.isSymmetric.apply_eigenvectorBasis _ _
  have hn (i) : 0 ≤ y i := hY.nonneg_eigenvalues _ _
  let f := fun i => min (y i) 1
  let h := fun i => if 1 < y i then (1:ℝ) else 0
  let g := fun i => if 1 < y i then (y i)⁻¹ else 1
  have hi (i) : h i = 0 ∨ h i = 1 := by unfold h; split <;> simp
  obtain ⟨H, hH⟩ := diagonal_proj V hi
  refine ⟨diagonal V f, H, diagonal_pos V (fun i => le_min (hn i) zero_le_one), ?_, ?_, ?_, ?_⟩
  · rw [diagonal_one V, diagonal_sub]
    exact diagonal_pos V fun i => sub_nonneg.mpr (min_le_right _ _)
  · rw [diagonal_ext V he, diagonal_sub]
    exact diagonal_pos V fun i => sub_nonneg.mpr (min_le_left _ _)
  · have hd : Y * diagonal V g = diagonal V f := by
      apply diagonal_ext
      intro i
      rw [Module.End.mul_apply, diagonal_apply, map_smul, he, smul_smul,
        ← Complex.ofReal_mul]
      have hl : g i * y i = f i := by
        by_cases hy : 1 < y i
        · simp only [g, hy, ite_true, f, min_eq_right hy.le, inv_mul_cancel₀ (by linarith : y i ≠ 0)]
        · simp [g, hy, f, min_eq_left (le_of_not_gt hy)]
      rw [hl]
    rw [← hd]
    exact LinearMap.range_comp_le_range _ _
  · symm
    rw [hH]
    apply diagonal_ext
    intro i
    rw [LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply, diagonal_apply]
    by_cases hy : 1 < y i
    · simp [h, hy, f, min_eq_right hy.le]
    · simp [h, hy, f, min_eq_left (le_of_not_gt hy), Module.End.mul_apply, he, diagonal_apply]

end MathLab.Fill

