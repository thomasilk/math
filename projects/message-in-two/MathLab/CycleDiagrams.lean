module

public import MathLab.CycleDirections

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- A finite family of algebraic correspondences. There is at least
one incoming and one outgoing edge at every vertex. -/
structure Diagram (S : Set ℂ) : Prop where
  finite : S.Finite
  out : ∀ x ∈ S, ∃ y ∈ S, Edge x y
  back : ∀ y ∈ S, ∃ x ∈ S, Edge x y

/-- All points of all finite diagrams, with no bound on size or degree. -/
def universePoints : Set ℂ := {x | ∃ S : Set ℂ, Diagram S ∧ x ∈ S}

variable {S T : Set ℂ} {x y u v : ℂ} {ι : Type} {z : ι → ℂ}

theorem Diagram.empty : Diagram ∅ :=
  ⟨Set.finite_empty, fun _ h => h.elim, fun _ h => h.elim⟩

theorem Diagram.union (h : Diagram S) (k : Diagram T) : Diagram (S ∪ T) := by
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

theorem Diagram.nonzero (h : Diagram S) (hx : x ∈ S) : x ≠ 0 := by
  obtain ⟨_,_,e⟩ := h.out _ hx
  exact e.source

theorem Diagram.flexible (h : Diagram S) (hd : Discrepancy) :
    Flexible (fun i : S => (i : ℂ)) := by
  let := h.finite.to_subtype
  have he : ∀ i : S, ∃ j : S, Edge i j := by
    intro i
    obtain ⟨w, hw, hu⟩ := h.out _ i.property
    exact ⟨⟨w,hw⟩, hu⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice he
  exact flexible_of_edges (s := s) hd hs

theorem Diagram.next_direction (h : Diagram S) (hd : Discrepancy) (hu : u ∈ S) (hv : v ∈ S)
    (he : Edge x u) (hf : Edge y v) (hs : direction x = direction y) :
    direction u = direction v :=
  (h.flexible hd).determined ⟨u,hu⟩ ⟨v,hv⟩ he hf hs

/-- Pick exactly one member of each rational line in S, keeping any
specified list of different lines unchanged. -/
theorem representatives (hz : ∀ i, z i ∈ S) (hl : DifferentLines z) :
    ∃ r : (direction '' S) → ℂ, (∀ t, r t ∈ S) ∧ (∀ t, direction (r t) = t.val) ∧
      ∀ (i : ι) (t : direction '' S), direction (z i) = t.val → r t = z i := by
  classical
  have hr : ∀ t : direction '' S, ∃ x ∈ S, direction x = t.val ∧ ∀ i,
      direction (z i) = t.val → x = z i := by
    intro t
    by_cases h : ∃ i, direction (z i) = t.val
    · obtain ⟨i,hi⟩ := h
      exact ⟨z i,hz i,hi,fun j hj => congrArg z (hl.inj (hi.trans hj.symm))⟩
    · obtain ⟨x,hx,he⟩ := t.property
      exact ⟨x,hx,he,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨r,h⟩ := Classical.axiomOfChoice hr
  exact ⟨r,fun t => (h t).1,fun t => (h t).2.1,fun i t => (h t).2.2 i⟩

/-- Project to rational lines. The induced map is a permutation, even
when the original correspondence is many-to-many. -/
theorem Diagram.permute (h : Diagram S) (hd : Discrepancy)
    {r : (direction '' S) → ℂ} (hr : ∀ t, r t ∈ S) (ht : ∀ t, direction (r t) = t.val) :
    ∃ s : Equiv.Perm (direction '' S), ∀ i, Edge (r i) (r (s i)) := by
  let := (h.finite.image direction).to_subtype
  have hex : ∀ t : direction '' S, ∃ u : direction '' S, Edge (r t) (r u) := by
    intro t
    obtain ⟨w,hw,he⟩ := h.out _ (hr t)
    let u : direction '' S := ⟨direction w,w,hw,rfl⟩
    exact ⟨u,he.replace (h.nonzero (hr u)) (ht u)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hex
  have hf' : Function.Surjective f := by
    intro u
    obtain ⟨x,hx,he⟩ := h.back _ (hr u)
    let t : direction '' S := ⟨direction x,x,hx,rfl⟩
    have hu := h.next_direction hd (hr (f t)) (hr u) (hf t) he (ht t)
    exact ⟨t,Subtype.ext (((ht _).symm.trans hu).trans (ht _))⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf',hf'⟩,hf⟩

theorem Diagram.independent (h : Diagram S) (hd : Discrepancy)
    (hz : ∀ i, z i ∈ S) (hl : DifferentLines z) : AlgebraicIndependent Liouvillian z := by
  let := (h.finite.image direction).to_subtype
  obtain ⟨r,hr,ht,hz'⟩ := representatives hz hl
  obtain ⟨s,he⟩ := h.permute hd hr ht
  have hi : DifferentLines r := by
    intro i j hij hm
    have hu := direction_eq (h.nonzero (hr i)) hm
    exact hij (Subtype.ext (((ht _).symm.trans hu).trans (ht _)))
  let f := fun i => (⟨direction (z i),z i,hz i,rfl⟩ : direction '' S)
  have hf : Function.Injective f := fun i j he => hl.inj (congrArg Subtype.val he)
  have he' : r ∘ f = z := funext fun i => hz' i (f i) rfl
  exact he' ▸ (finite_edges hd he hi).comp f hf

end MathLab.ExpCycle

