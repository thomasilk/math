module

public import MathLab.InfoTracks

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs

variable {m n p u v w : ℕ}

omit [Fintype A] in
/-- One set of at most w cells can meet *every* member of a finite
nested family as fully as its budget allows. Find the last oversized
member, fill all smaller ones, and use any remaining cells in that member. -/
theorem cap_chain [DecidableEq A] (t : Fin m → Finset A) (ht : Antitone t) (w : ℕ) :
    ∃ r : Finset A, r.card ≤ w ∧ ∀ i, (t i ∩ r).card = min w (t i).card := by
  have small : ∃ s : Finset A, s.card ≤ w ∧ (s = ∅ ∨ ∃ j, s = t j) ∧
      ∀ j, (t j).card ≤ w → t j ⊆ s := by
    let l := univ.filter fun i => (t i).card ≤ w
    by_cases h : l.Nonempty
    · let j := l.min' h
      have h' := (mem_filter.mp (min'_mem l h)).2
      exact ⟨t j,h',Or.inr ⟨j,rfl⟩,fun a ha => ht (min'_le l a (mem_filter.mpr ⟨mem_univ _,ha⟩))⟩
    · exact ⟨∅,by simp,Or.inl rfl,fun i hi => (h ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩
  obtain ⟨s,hs,hs',hs''⟩ := small
  let l := univ.filter fun i => w < (t i).card
  by_cases h : l.Nonempty
  · let j := l.max' h
    have hj : w < (t j).card := (mem_filter.mp (max'_mem l h)).2
    have hst : s ⊆ t j := by
      rcases hs' with rfl | ⟨i,rfl⟩
      · exact empty_subset _
      apply ht
      by_contra! hi
      exact (not_lt.mpr hs) (hj.trans_le (card_le_card (ht hi.le)))
    obtain ⟨r,hsr,hrt,he⟩ := exists_subsuperset_card_eq hst hs hj.le
    refine ⟨r,he.le,?_⟩
    intro i
    rcases le_or_gt (t i).card w with hi|hi
    · rw [min_eq_right hi, inter_eq_left.mpr (Subset.trans (hs'' i hi) hsr)]
    · have hij : i ≤ j := le_max' l i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      rw [min_eq_left hi.le, inter_eq_right.mpr (Subset.trans hrt (ht hij)),he]
  · refine ⟨s,hs,?_⟩
    intro i
    have hi : (t i).card ≤ w := le_of_not_gt (fun e => h ⟨i, mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    rw [min_eq_right hi,inter_eq_left.mpr (hs'' i hi)]

def start (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

theorem start_card {k : ℕ} (h : k ≤ n) : (start n k).card = k := by
  rw [start, Fin.card_filter_val_lt, min_eq_right h]

theorem start_mono (n : ℕ) : Monotone (start n) := by
  intro a b hab i hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 hab⟩

/-- Allow every level of every feasible rectangle plan simultaneously. -/
theorem plan_lower {b c : Fin m → ℕ} (h : Plan n p u v b c) (w : ℕ) :
    ∃ s : Finset (Fin m × Fin n × Fin p), tracks s u v w ∧ s.card = value w b c := by
  obtain ⟨hb,hc,hb',hc',hu,hv⟩ := h
  let t := fun i => start n (b i) ×ˢ start p (c i)
  have anti : Antitone t := by
    intro i j e
    exact product_subset_product ((start_mono n) (hb e)) ((start_mono p) (hc e))
  obtain ⟨r,hr,he⟩ := cap_chain t anti w
  let s := (univ : Finset (Fin m × Fin n × Fin p)).filter fun q => q.2 ∈ t q.1 ∩ r
  have hs (i : Fin m) : fiber s i = t i ∩ r := by
    ext x
    simp [s]
  refine ⟨s,⟨?_,?_,?_⟩,?_⟩
  · rw [split_card]
    apply le_trans _ hu
    apply sum_le_sum
    intro i _
    rw [fiber_view, hs, ← start_card (hb' i)]
    apply card_le_card
    intro z hz
    simp only [mem_image] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    exact (mem_product.mp (mem_inter.mp hq).1).1
  · rw [split_card]
    apply le_trans _ hv
    apply sum_le_sum
    intro i _
    rw [fiber_view, hs, ← start_card (hc' i)]
    apply card_le_card
    intro z hz
    simp only [mem_image] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    exact (mem_product.mp (mem_inter.mp hq).1).2
  · refine (card_le_card ?_).trans hr
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact (mem_inter.mp (mem_filter.mp hq).2).2
  · rw [split_card]
    apply sum_congr rfl
    intro i _
    rw [hs,he]
    simp only [t,card_product,start_card (hb' i),start_card (hc' i)]

/-- Exact finite answer. Search pairs of decreasing integer lists
instead of subsets of a three-dimensional box. -/
theorem exact_plan {k : ℕ} :
    (∃ s : Finset (Fin m × Fin n × Fin p), tracks s u v w ∧ k ≤ s.card) ↔
    ∃ b c : Fin m → ℕ, Plan n p u v b c ∧ k ≤ value w b c := by
  constructor
  · rintro ⟨s,h,hk⟩
    obtain ⟨b,c,hp,he⟩ := plan_upper s h
    exact ⟨b,c,hp,hk.trans he⟩
  · rintro ⟨b,c,hp,hk⟩
    obtain ⟨s,h,he⟩ := plan_lower hp w
    exact ⟨s,h,hk.trans_eq he.symm⟩

end Pairs

end MathLab.FiniteInfo

