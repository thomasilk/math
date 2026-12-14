module

public import MathLab.WaveRolle
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

/-! Realize prescribed distances by factoring the matrix of inner products. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Matrix
open scoped MatrixOrder
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem realize_gram (hd : Fintype.card ι ≤ Module.finrank ℝ E)
    {A : Matrix ι ι ℝ} (h : A.PosSemidef) :
    ∃ z : ι → E, ∀ i j, inner ℝ (z i) (z j) = A i j := by
  classical
  let e : ι ↪ Fin (Module.finrank ℝ E) :=
    (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hd)
  let v : ι → E := (stdOrthonormalBasis ℝ E) ∘ e
  have hv : Orthonormal ℝ v := (stdOrthonormalBasis ℝ E).orthonormal.comp e e.injective
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i => ∑ j, B j i • v j,fun i j => ?_⟩
  rw [hv.inner_sum (fun l => B l i) (fun l => B l j),star_eq_conjTranspose,Matrix.mul_apply]
  simp [conjTranspose_apply]

def edgeGram (o : ι) (D : ι → ι → ℝ) : Matrix {i // i ≠ o} {i // i ≠ o} ℝ :=
  Matrix.of fun i j => (D i o ^ 2 + D j o ^ 2 - D i j ^ 2)/2

theorem realize_edges (hd : Fintype.card ι ≤ Module.finrank ℝ E + 1)
    (o : ι) {D : ι → ι → ℝ} (hn : ∀ i j, 0 ≤ D i j) (hz : ∀ i, D i i = 0)
    (hs : ∀ i j, D i j = D j i) (hp : (edgeGram o D).PosSemidef) :
    ∃ z : ι → E, ∀ i j, ‖z i-z j‖ = D i j := by
  classical
  let T := {i // i ≠ o}
  have ht : Fintype.card T = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl (fun i => i=o),Fintype.card_subtype_eq]
  obtain ⟨v,hv⟩ := realize_gram (E := E) (ι := T) (by omega) hp
  have hnorm (i : T) : ‖v i‖ ^ 2 = D i o ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,hv,edgeGram,Matrix.of_apply,hz]
    ring
  let z := fun i : ι => if h : i = o then (0:E) else v ⟨i,h⟩
  refine ⟨z,fun i j => ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (hn i j)]
  by_cases hi : i = o
  · subst i
    by_cases hj : j = o
    · simp [hj,hz]
    simp only [z,dite_eq_left rfl,dite_eq_right hj,zero_sub,norm_neg]
    rw [hnorm,hs]
  by_cases hj : j = o
  · subst j
    simp only [z,dite_eq_left rfl,dite_eq_right hi,sub_zero]
    rw [hnorm]
  simp only [z,dite_eq_right hi,dite_eq_right hj,norm_sub_sq_real,hnorm,hv,edgeGram,Matrix.of_apply]
  ring

end MathLab.Waves

