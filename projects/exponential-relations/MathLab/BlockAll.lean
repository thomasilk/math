module

public import MathLab.BlockSeparate

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


variable {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)] (p : ∀ i, Form (A i))
  (j : ∀ i, A i)

theorem independent (hd : Discrepancy) (hi : different p) :
    AlgebraicIndependent Outer.L (entries p j) := by
  apply algebraicIndependent_of_finite_type
  intro T ht
  let := ht.fintype
  apply Free.independent
  intro B v
  choose d hd0 hd1 hd2 using fun i : T => move p j hd hi T ht i (v i)
  refine ⟨∑ i, d i,?_,?_⟩
  · intro a _
    change Outer.sample (a : ℂ) (∑ i, d i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => hd0 i a.property)
  · intro i
    change Outer.sample (entries p j i.val) (∑ k, d k) = v i
    rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact hd1 i
    · intro k _ hki
      exact hd2 k i (Ne.symm hki)

theorem necessary (h : AlgebraicIndependent Outer.L (entries p j)) : different p := by
  have he : AlgebraicIndependent ℚ (fun i => (p i).t) := by
    have h0 : AlgebraicIndependent ℚ (entries p j) :=
      h.restrictScalars (algebraMap ℚ Outer.L).injective
    have h1 := h0.comp (fun i => (⟨i,j i⟩ : Σ k, A k))
      (fun _ _ e => congrArg Sigma.fst e)
    simpa [Function.comp_def,entries,Form.value] using h1
  intro i k e
  by_contra hn
  have hu := he.transcendental_adjoin (s := {k}) (show i ∉ ({k} : Set ι) from hn)
  rw [Set.image_singleton] at hu
  exact hu ((p i).equivalent_alg (p k) e)

/-- The complete test, valid even for infinite collections of different
sizes. The i-th equation supplies its primary input in place of any
one exponential of our choice. -/
theorem classification (hd : Discrepancy) :
    AlgebraicIndependent Outer.L (entries p j) ↔ different p :=
  ⟨necessary p j,independent p j hd⟩

end MathLab.Blocks

