module

public import MathLab.CyclePartial

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- Every vertex has at least one outgoing and one incoming edge, and
the network is finite. We do not assume the edges are unique. -/
structure Network (S : Set ℂ) : Prop where
  finite : S.Finite
  out : ∀ x ∈ S, ∃ y ∈ S, Step x y
  back : ∀ y ∈ S, ∃ x ∈ S, Step x y

/-- All points returning after any finite succession of exponential steps
with arbitrary nonzero algebraic multipliers. -/
def points : Set ℂ := {x | ∃ S : Set ℂ, Network S ∧ x ∈ S}

variable {S T : Set ℂ}

theorem Network.empty : Network ∅ :=
  ⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim⟩

theorem Network.union (h : Network S) (k : Network T) : Network (S ∪ T) := by
  refine ⟨h.finite.union k.finite, ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨y, hy, e⟩ := h.out x hx
      exact ⟨y, .inl hy, e⟩
    · obtain ⟨y, hy, e⟩ := k.out x hx
      exact ⟨y, .inr hy, e⟩
  · rintro x (hx | hx)
    · obtain ⟨y, hy, e⟩ := h.back x hx
      exact ⟨y, .inl hy, e⟩
    · obtain ⟨y, hy, e⟩ := k.back x hx
      exact ⟨y, .inr hy, e⟩

theorem Network.outgoing (h : Network S) :
    ∃ f : S → S, ∀ x : S, Step x (f x) := by
  apply Classical.axiomOfChoice (β := fun _ : S => S) (r := fun x y => Step x y)
  intro x
  obtain ⟨y, hy, e⟩ := h.out x x.property
  exact ⟨⟨y, hy⟩, e⟩

/-- A point can have only one successor in a finite network. Even if it
occurs in two cycles with different descriptions, the next point is forced. -/
theorem Network.unique (h : Network S) (hd : Discrepancy)
    {x y w : ℂ} (hy : y ∈ S) (hw : w ∈ S) (a : Step x y) (b : Step x w) : y = w := by
  let := h.finite.to_subtype
  obtain ⟨f, hf⟩ := h.outgoing
  obtain ⟨d, hv⟩ := translate (z := fun i : S => (i : ℂ)) hd (s := f) hf
  have e := (a.rate_eq d).symm.trans (b.rate_eq d)
  have he : d y = 1 := hv ⟨y, hy⟩
  have hg : d w = 1 := hv ⟨w, hw⟩
  rw [he, hg, one_div, one_div] at e
  exact inv_injective e

theorem Network.circuit (h : Network S) (hd : Discrepancy) :
    Nonempty (Circuit fun i : S => (i : ℂ)) := by
  let := h.finite.to_subtype
  obtain ⟨f, hf⟩ := h.outgoing
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, e⟩ := h.back y y.property
    let i : S := ⟨x, hx⟩
    exact ⟨i, Subtype.ext (h.unique hd (f i).property y.property (hf i) e)⟩
  let g := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  exact ⟨⟨g, hf, Subtype.val_injective⟩⟩

theorem contains_finite (ht : T.Finite) (h : T ⊆ points) :
    ∃ S, Network S ∧ T ⊆ S := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨∅, Network.empty, Set.Subset.rfl⟩
  | @insert a T _ _ ih =>
    obtain ⟨S, u, b⟩ := ih ((Set.subset_insert _ _).trans h)
    obtain ⟨V, v, e⟩ := h (Set.mem_insert _ _)
    exact ⟨V ∪ S, v.union u, Set.insert_subset (.inl e) (fun _ hx => .inr (b hx))⟩

/-- All points in all finite networks are algebraically independent, simultaneously. -/
theorem joint (hd : Discrepancy) : AlgebraicIndependent Liouvillian (fun i : points => (i : ℂ)) := by
  classical
  apply algebraicIndependent_of_finite points
  intro T h ht
  obtain ⟨S, u, b⟩ := contains_finite ht h
  let := u.finite.to_subtype
  obtain ⟨c⟩ := u.circuit hd
  exact ((c.coordinates hd).independent hd).comp (Set.inclusion b) (Set.inclusion_injective b)

end MathLab.ExpCycle

