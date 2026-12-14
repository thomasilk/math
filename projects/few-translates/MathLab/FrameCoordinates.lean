import MathLab.FrameOrbit

/-! Coordinate subspaces and their orthogonal projections. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical

variable {I : Type} [Fintype I] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (V : OrthonormalBasis I ℂ E)

omit [FiniteDimensional ℂ E] in
def mask (s : Finset I) : Module.End ℂ E :=
  diagonal V fun i => if i ∈ s then 1 else 0

def coords (s : Finset I) := LinearMap.range (mask V s)

omit [FiniteDimensional ℂ E] in
theorem mask_apply (s : Finset I) (i : I) :
    mask V s (V i) = if i ∈ s then V i else 0 := by
  rw [mask, diagonal_apply]
  split <;> simp_all

theorem coords_proj (s : Finset I) : proj (coords V s) = mask V s := by
  have he : IsIdempotentElem (mask V s) := by
    change mask V s * mask V s = mask V s
    apply V.toBasis.ext
    intro i
    change (mask V s) (mask V s (V i)) = mask V s (V i)
    by_cases h : i ∈ s <;> simp [mask_apply, h]
  have hp : (mask V s).IsPositive :=
    diagonal_pos V fun i => by split <;> simp
  obtain ⟨_, h⟩ := (mask V s).isSymmetricProjection_iff_eq_coe_starProjection_range.mp
    ((LinearMap.isSymmetricProjection_iff _).mpr ⟨he,hp.isSymmetric⟩)
  exact h.symm

omit [FiniteDimensional ℂ E] in
theorem mask_trace (s : Finset I) : tr (mask V s) = (s.card : ℝ) := by
  have he := trace_diag V (diagonal_apply V (fun i => if i ∈ s then 1 else 0)) 1
  simp only [pow_one] at he
  rw [mask, he]
  simp

theorem coords_rank (s : Finset I) : finrank ℂ ↥(coords V s) = s.card := by
  apply Nat.cast_injective (R := ℝ)
  rw [← proj_trace, coords_proj, mask_trace]

omit [FiniteDimensional ℂ E] in
theorem coords_mono {s t : Finset I} (h : s ⊆ t) : coords V s ≤ coords V t := by
  have he : mask V t * mask V s = mask V s := by
    apply V.toBasis.ext
    intro i
    change (mask V t) (mask V s (V i)) = mask V s (V i)
    by_cases hi : i ∈ s
    · simp [mask_apply, hi, h hi]
    · simp [mask_apply, hi]
  rintro _ ⟨x, rfl⟩
  exact ⟨mask V s x, DFunLike.congr_fun he x⟩

end MathLab.Fill.Stars

