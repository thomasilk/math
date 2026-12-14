import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
The live coordinates are a copies of each k-subset of G. There
are d extra coordinates that never appear. A star is the set of
live coordinates whose underlying subset contains the given label.
-/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
variable {G : Type} [Fintype G] {k a d : ℕ}

abbrev Choices (G : Type) [Fintype G] (k : ℕ) := ↥(powersetCard k (univ : Finset G))
abbrev Index (G : Type) [Fintype G] (k a d : ℕ) := (Choices G k × Fin a) ⊕ Fin d

def live : Finset (Index G k a d) := univ.map Function.Embedding.inl

def avoid (L : Finset G) : Finset (Choices G k) := univ.filter (fun u => Disjoint u.val L)

def survive (L : Finset G) : Finset (Index G k a d) :=
  (avoid L ×ˢ univ).map Function.Embedding.inl

def hit (L : Finset G) : Finset (Index G k a d) := live \ survive L

theorem size_choice (u : Choices G k) : u.val.card = k :=
  (mem_powersetCard.mp u.property).2

theorem size_choices : Fintype.card (Choices G k) = (Fintype.card G).choose k := by
  unfold Choices
  rw [Fintype.card_coe, card_powersetCard, card_univ]

theorem size_index :
    Fintype.card (Index G k a d) = (Fintype.card G).choose k * a + d := by
  unfold Index
  rw [Fintype.card_sum, Fintype.card_prod, size_choices, Fintype.card_fin, Fintype.card_fin]

theorem size_live : (live : Finset (Index G k a d)).card = (Fintype.card G).choose k * a := by
  rw [live, card_map, card_univ, Fintype.card_prod, size_choices, Fintype.card_fin]

theorem size_avoid (L : Finset G) :
    (avoid L : Finset (Choices G k)).card = (Fintype.card G - L.card).choose k := by
  let f := Function.Embedding.subtype (fun u => u ∈ powersetCard k (univ : Finset G))
  have he : (avoid L : Finset (Choices G k)).map f = powersetCard k (univ \ L) := by
    ext u
    rw [mem_map, mem_powersetCard, subset_sdiff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨subset_univ _, (mem_filter.mp hv).2⟩, size_choice v⟩
    · rintro ⟨⟨h, hd⟩, hu⟩
      exact ⟨⟨u, mem_powersetCard.mpr ⟨h,hu⟩⟩, mem_filter.mpr ⟨mem_univ _,hd⟩, rfl⟩
  rw [← card_map f, he, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]

theorem size_hit (L : Finset G) :
    (hit L : Finset (Index G k a d)).card +
      (Fintype.card G - L.card).choose k * a = (Fintype.card G).choose k * a := by
  have hs : (survive L : Finset (Index G k a d)) ⊆ live := map_subset_map.mpr (subset_univ _)
  have he : (survive L : Finset (Index G k a d)).card = (Fintype.card G - L.card).choose k * a := by
    rw [survive, card_map, card_product, size_avoid, card_univ, Fintype.card_fin]
  rw [← he, hit, card_sdiff_add_card_eq_card hs, size_live]

theorem left_live (i : Choices G k × Fin a) :
    (Sum.inl i : Index G k a d) ∈ live := by
  exact mem_map.mpr ⟨i, mem_univ _, rfl⟩

theorem right_dead (i : Fin d) : (Sum.inr i : Index G k a d) ∉ live := by
  simp [live, Function.Embedding.inl]

theorem left_hit (i : Choices G k × Fin a) (L : Finset G) :
    (Sum.inl i : Index G k a d) ∈ hit L ↔ ¬Disjoint i.1.val L := by
  rw [hit, mem_sdiff, and_iff_right (left_live i)]
  apply not_congr
  rw [survive, mem_map]
  constructor
  · rintro ⟨j, hj, hj'⟩
    have hij : j = i := Sum.inl.inj hj'
    subst j
    exact (mem_filter.mp (mem_product.mp hj).1).2
  · exact fun h => ⟨i, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, mem_univ _⟩, rfl⟩

theorem right_miss (i : Fin d) (L : Finset G) : (Sum.inr i : Index G k a d) ∉ hit L :=
  fun h => right_dead i (mem_sdiff.mp h).1

theorem in_star (i : Choices G k × Fin a) (g : G) :
    (Sum.inl i : Index G k a d) ∈ hit {g} ↔ g ∈ i.1.val := by
  rw [left_hit, disjoint_singleton_right, not_not]

theorem star_subset {g : G} {L : Finset G} (h : g ∈ L) :
    (hit {g} : Finset (Index G k a d)) ⊆ hit L := by
  rintro (i|i) hi
  · exact (left_hit i L).mpr (fun he => disjoint_left.mp he ((in_star i g).mp hi) h)
  · exact (right_miss _ _ hi).elim

end MathLab.Fill.Stars

