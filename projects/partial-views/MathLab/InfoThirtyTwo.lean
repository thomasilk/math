module

public import MathLab.InfoSlices

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs

omit [Fintype A] [Fintype B] [Fintype C] in
/-- A two-part code. Controlling one report of its slices suffices to
bound the whole report consisting of that track and the first. -/
theorem view_bound [DecidableEq B] (f : B → C) (a : Finset A) (x : A) (s t : Finset B)
    (u v : Finset C) (ha : a.card = 5) (hu : u.card = 6) (hv : v.card = 2)
    (hs : ∀ b ∈ s, f b ∈ u) (ht : ∀ b ∈ t, f b ∈ v) :
    (view f (a ×ˢ s ∪ ({x} : Finset A) ×ˢ t)).card ≤ 32 := by
  have h : view f (a ×ˢ s ∪ ({x} : Finset A) ×ˢ t) ⊆
      a ×ˢ u ∪ ({x} : Finset A) ×ˢ v := by
    intro z hz
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hp with h | h
    · exact mem_union_left _ <| mem_product.mpr ⟨(mem_product.mp h).1,hs _ (mem_product.mp h).2⟩
    · exact mem_union_right _ <| mem_product.mpr ⟨(mem_product.mp h).1,ht _ (mem_product.mp h).2⟩
  apply (card_le_card h).trans
  exact (card_union_le _ _).trans (by simp [ha,hu,hv])

theorem pieces (h : 6 ≤ Fintype.card A) :
    ∃ t u v : Finset A, t ⊆ u ∧ u ⊆ v ∧ t.card = 2 ∧ u.card = 4 ∧ v.card = 6 := by
  obtain ⟨v,_,hv⟩ := exists_subset_card_eq (show 6 ≤ (univ : Finset A).card by simpa)
  obtain ⟨u,hu,he⟩ := exists_subset_card_eq (show 4 ≤ v.card by omega)
  obtain ⟨t,ht,hh⟩ := exists_subset_card_eq (show 2 ≤ u.card by omega)
  exact ⟨t,u,v,ht,hu,hh,he,hv⟩

/-- A witness using six values on each track. Take five copies of a
6 by 6 square with a 2 by 2 corner removed, then one 2 by 2 square
at the opposite corner. -/
theorem attain (ha : 6 ≤ Fintype.card A) (hb : 6 ≤ Fintype.card B) (hc : 6 ≤ Fintype.card C) :
    ∃ s : Finset (A × B × C), s.card = 164 ∧ (view Prod.fst s).card ≤ 32 ∧
      (view Prod.snd s).card ≤ 32 ∧ (s.image Prod.snd).card ≤ 32 := by
  obtain ⟨a,_,he⟩ := exists_subset_card_eq (show 5 ≤ (univ : Finset A).card by simpa using
    (show 5 ≤ Fintype.card A by omega))
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card (show a.card < (univ : Finset A).card by
    rw [card_univ]; omega)
  obtain ⟨b,d,u,hd,hu,h2,h4,h6⟩ := pieces hb
  obtain ⟨c,e,v,he',hv,h2',h4',h6'⟩ := pieces hc
  let s := d ×ˢ v ∪ (u \ d) ×ˢ e
  let t := b ×ˢ c
  have hs : s.card = 32 := by
    have h : Disjoint d (u \ d) :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
    unfold s
    rw [card_union_of_disjoint (disjoint_product.mpr (Or.inl h)),
      card_product, card_product, card_sdiff_of_subset hu,h4,h6,h6',h4']
  have hts : t ⊆ s := by
    intro p hp
    exact mem_union_left _ <| mem_product.mpr ⟨hd (mem_product.mp hp).1,hv (he' (mem_product.mp hp).2)⟩
  have hsu (p : B × C) (hp : p ∈ s) : p.1 ∈ u := by
    rcases mem_union.mp hp with h | h
    · exact hu (mem_product.mp h).1
    · exact (mem_sdiff.mp (mem_product.mp h).1).1
  have hsv (p : B × C) (hp : p ∈ s) : p.2 ∈ v := by
    rcases mem_union.mp hp with h | h
    · exact (mem_product.mp h).2
    · exact hv (mem_product.mp h).2
  refine ⟨a ×ˢ s ∪ ({x} : Finset A) ×ˢ t, ?_,
    view_bound Prod.fst a x s t u b he h6 h2 hsu (fun _ h => (mem_product.mp h).1),
    view_bound Prod.snd a x s t v c he h6' h2' hsv (fun _ h => (mem_product.mp h).2), ?_⟩
  · rw [card_union_of_disjoint (disjoint_product.mpr (Or.inl (disjoint_singleton_right.mpr hx)))]
    simp [he,hs,t,h2,h2']
  · have h : (a ×ˢ s ∪ ({x} : Finset A) ×ˢ t).image Prod.snd ⊆ s := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (mem_union.mp hq).elim (fun h => (mem_product.mp h).2)
        (fun h => hts (mem_product.mp h).2)
    exact (card_le_card h).trans_eq hs

def fits (s : Finset (A × B × C)) : Prop :=
  (s.image (fun z => (z.1,z.2.1))).card ≤ 2^5 ∧
  (s.image (fun z => (z.1,z.2.2))).card ≤ 2^5 ∧ (s.image Prod.snd).card ≤ 2^5

/-- For five binary digits in each of three tracks, let each pair have
at most 2^5 possible reports. The largest possible code has size 164. -/
theorem five :
    let T := Fin 5 → Bool
    IsGreatest {m : ℕ | ∃ s : Finset (T × T × T), s.card = m ∧ fits s} 164 := by
  let T := Fin 5 → Bool
  have h : 6 ≤ Fintype.card T := by simp [T]
  refine ⟨attain h h h, ?_⟩
  rintro m ⟨s,rfl,h₁,h₂,h₃⟩
  exact bound s h₁ h₂ h₃

end Pairs

end MathLab.FiniteInfo

