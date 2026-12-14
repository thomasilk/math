module

public import MathLab.FieldSpan

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι J : Type} {x : J → ℂ} {u : ι → ℂ}
local notation "F" => Liouvillian

/-- Only finitely many logarithms are needed for any finite list of forms. -/
theorem finite_cover [Finite ι] (hu : ∀ i, u i ∈ E) :
    ∃ T : Finset ℂ, (T : Set ℂ) ⊆ W ∧ ∀ i, u i ∈ Submodule.span F (T : Set ℂ) := by
  classical
  let _ := Fintype.ofFinite ι
  choose S hs he using fun i => Submodule.mem_span_finite_of_mem_span (hu i)
  refine ⟨Finset.univ.biUnion S,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp ha
    exact hs i h
  · intro i
    exact Submodule.span_mono
      (show (S i : Set ℂ) ⊆ ((Finset.univ.biUnion S : Finset ℂ) : Set ℂ) from
        fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩) (he i)

/-- A finite family of elements of E can be written as affine forms in
a common list of independent logarithms. -/
theorem basis_cover [Finite ι] (hd : Discrepancy) (hu : ∀ i, u i ∈ E) :
    ∃ (J : Type) (_ : Finite J) (x : J → ℂ),
      (∀ j, x j ∈ W) ∧ AlgebraicIndependent F x ∧ ∀ i, u i ∈ flatSpan x := by
  obtain ⟨T,ht,he⟩ := finite_cover hu
  let v : T → ℂ := fun a => a.val
  obtain ⟨J,r,hr,hs,hi⟩ := exists_linearIndependent' ℚ (Liouvillian.toSubmodule.mkQ ∘ v)
  have hw (j : J) : (v ∘ r) j ∈ W := ht (r j).property
  refine ⟨J, Finite.of_injective r hr, v ∘ r, hw, logarithm_independent hd hw hi,?_⟩
  have hh : Submodule.span F (T : Set ℂ) ≤ flatSpan (v ∘ r) := by
    apply Submodule.span_le.mpr
    intro b hb
    apply flat_of_Q
    rw [Function.comp_assoc] at hs
    rw [hs]
    exact Submodule.subset_span ⟨⟨b,hb⟩,rfl⟩
  exact fun i => hh (he i)

end MathLab.ClosedTuples

