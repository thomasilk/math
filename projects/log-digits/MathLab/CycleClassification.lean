module

public import MathLab.CycleDiagrams
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

variable {S : Set ℂ} {ι : Type} {z : ι → ℂ} {x : ℂ}

theorem finite_diagram (hs : S.Finite) (h : S ⊆ universePoints) :
    ∃ T, Diagram T ∧ S ⊆ T := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨∅, Diagram.empty, Set.Subset.rfl⟩
  | @insert a S _ _ ih =>
    obtain ⟨T, u, b⟩ := ih ((Set.subset_insert _ _).trans h)
    obtain ⟨V, v, e⟩ := h (Set.mem_insert _ _)
    exact ⟨V ∪ T, v.union u, Set.insert_subset (.inl e) (fun _ hx => .inr (b hx))⟩

/-- All algebraic-exponential diagrams can be tested simultaneously, even
when they overlap. A family on them is algebraically independent over the
Liouvillian numbers precisely when it meets each rational line at most once. -/
theorem classification (hd : Discrepancy) (hz : ∀ i, z i ∈ universePoints) :
    AlgebraicIndependent Liouvillian z ↔ DifferentLines z := by
  refine ⟨different_of_independent, fun hi => ?_⟩
  apply algebraicIndependent_of_finite_type
  intro T ht
  have he : z '' T ⊆ universePoints := Set.image_subset_iff.mpr (fun i _ => hz i)
  obtain ⟨S, h, hh⟩ := finite_diagram (ht.image z) he
  apply h.independent hd (z := fun i : T => z i)
  · exact fun i => hh ⟨i,i.property,rfl⟩
  · exact fun i j hij => hi i j (fun h => hij (Subtype.ext h))

theorem transcendental_on_diagram (hd : Discrepancy) (hx : x ∈ universePoints) :
    Transcendental Liouvillian x := by
  have hi := (classification (z := fun _ : Unit => x) hd fun _ => hx).mpr
    (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
  exact hi.transcendental ()

theorem Coupled.member (hx : Coupled x) : x ∈ universePoints := by
  have he : Edge x x := ⟨hx.nz,hx.nz,hx.forward,hx.backward⟩
  have ho : ∀ t ∈ ({x} : Set ℂ), ∃ y ∈ ({x} : Set ℂ), Edge t y := by
    rintro t (rfl : t = x)
    exact ⟨t,rfl,he⟩
  have hb : ∀ t ∈ ({x} : Set ℂ), ∃ y ∈ ({x} : Set ℂ), Edge y t := by
    rintro t (rfl : t = x)
    exact ⟨t,rfl,he⟩
  exact ⟨{x},⟨Set.finite_singleton _,ho,hb⟩,rfl⟩

theorem Coupled.transcendental (hx : Coupled x) (hd : Discrepancy) :
    Transcendental Liouvillian x := transcendental_on_diagram hd hx.member

theorem Coupled.outside (hx : Coupled x) (hd : Discrepancy) : x ∉ Liouvillian :=
  fun h => hx.transcendental hd (isAlgebraic_algebraMap (A := ℂ) (⟨x,h⟩ : Liouvillian))

end MathLab.ExpCycle

