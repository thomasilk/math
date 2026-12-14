import MathLab.FramePartial

/-! A coordinate projection keeps the intersection of two sets. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {I : Type} [Fintype I] (V : OrthonormalBasis I ℂ E)

omit [FiniteDimensional ℂ E] in
theorem mask_mul (s t : Finset I) : mask V s * mask V t = mask V (s ∩ t) := by
  apply V.toBasis.ext
  intro i
  change mask V s (mask V t (V i)) = mask V (s ∩ t) (V i)
  by_cases hi : i ∈ t <;> simp [mask_apply,hi]

omit [FiniteDimensional ℂ E] in
theorem mask_zero : mask V ∅ = 0 := by
  apply V.toBasis.ext
  intro i
  change mask V ∅ (V i) = 0
  simp [mask_apply]

omit [FiniteDimensional ℂ E] in
theorem mask_idem (s : Finset I) : mask V s * mask V s = mask V s := by
  rw [mask_mul,inter_self]

omit [FiniteDimensional ℂ E] in
theorem mask_symm (s : Finset I) : (mask V s).IsSymmetricProjection := by
  exact (LinearMap.isSymmetricProjection_iff _).mpr ⟨mask_idem V s,
    (diagonal_pos V (fun i => (show (0:ℝ) ≤ if i ∈ s then 1 else 0 by split <;> simp))).isSymmetric⟩

theorem view_subspace (A T U : Finset I) :
    ((coords V A).comap (coords V T).subtype).map (partialMap (coords V T) (coords V U)) ≤
      coords V (U ∩ A) := by
  rintro _ ⟨x,hx,rfl⟩
  have hh : (coords V T).subtype x ∈ LinearMap.range (mask V A) := hx
  obtain ⟨y,hy⟩ := hh
  refine ⟨y,?_⟩
  rw [partialMap, comp_apply, coords_proj, ← hy]
  exact DFunLike.congr_fun (mask_mul V U A).symm y

omit [FiniteDimensional ℂ E] in
theorem squared_mix {A B : Finset I} (h : Disjoint A B) (s t : ℝ) :
    tr ((s • mask V A + t • mask V B)^2) = s^2*A.card+t^2*B.card := by
  have he : mask V A * mask V B = 0 := by rw [mask_mul,disjoint_iff_inter_eq_empty.mp h,mask_zero]
  have hf : mask V B * mask V A = 0 := by rw [mask_mul,disjoint_iff_inter_eq_empty.mp h.symm,mask_zero]
  rw [sq,add_mul,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,he,hf,smul_zero,add_zero,zero_add,mask_idem,
    smul_smul,tr_add,tr_smul,mask_trace,sq]

end MathLab.Fill.Stars
