module

public import MathLab.InfoPlane

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs

/-- Elementary accounting on an arbitrary collection of slices.
The last assumption follows because any pair of slices has union
of at most 32 cells, and their intersection fits in both rectangles. -/
theorem accounting {v b c : A → ℕ} (hv : ∀ i, v i ≤ 32)
    (hb : (∑ i, b i) ≤ 32) (hc : (∑ i, c i) ≤ 32)
    (hr : ∀ i, v i ≤ b i * c i)
    (hu : ∀ i j, v i + v j ≤ 32 + min (b i) (b j) * min (c i) (c j)) :
    (∑ i, v i) ≤ 164 := by
  let special := fun i => b i = 5 ∧ c i = 6 ∨ b i = 6 ∧ c i = 5
  by_cases h : ∀ i, special i → v i ≤ 28
  · exact afford hv hb hc (l := 7) (r := 7) rfl (fun i => neutral (hv i) (hr i) (h i))
  push Not at h
  obtain ⟨j,hj,h29⟩ := h
  obtain ⟨k,hk,hm⟩ := exists_max_image (univ.filter special) v ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hi : ∀ i, special i → v i ≤ v k := fun i hi => hm _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have hk' := (mem_filter.mp hk).2
  have hw : v k = 29 ∨ v k = 30 := by
    have ha := hr k
    have := hi j hj
    rcases hk' with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] at ha <;> omega
  have he : 64 - 2*v k + (2*v k - 50) = 14 := by omega
  rcases hk' with ⟨h,h'⟩|⟨h,h'⟩
  · refine afford hv hb hc he (fun i => slanted (hv i) (hr i) hw (hi i) ?_)
    simpa only [h,h'] using hu i k
  · refine afford hv hc hb he (fun i => slanted (hv i) ((hr i).trans_eq (Nat.mul_comm _ _))
      hw (fun hh => hi i ?_) ?_)
    · unfold special
      tauto
    · rw [Nat.mul_comm]
      simpa only [h,h'] using hu i k

def fiber (s : Finset (A × B)) (x : A) : Finset B :=
  (s.filter (fun p => p.1 = x)).image Prod.snd

omit [Fintype A] [Fintype B] in
@[simp] theorem mem_fiber {s : Finset (A × B)} {x : A} {y : B} :
    y ∈ fiber s x ↔ (x,y) ∈ s := by
  simp [fiber,Finset.mem_image]

omit [Fintype B] in
theorem split_card (s : Finset (A × B)) : s.card = ∑ a, (fiber s a).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro a _
  refine (card_image_of_injOn ?_).symm
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

def view (f : B → C) (s : Finset (A × B)) := s.image (fun p => (p.1, f p.2))

omit [Fintype A] [Fintype B] [Fintype C] in
theorem fiber_view (f : B → C) (s : Finset (A × B)) (a : A) :
    fiber (view f s) a = (fiber s a).image f := by
  ext x
  simp [view, mem_image]

omit [Fintype A] [Fintype B] in
theorem rectangle (s : Finset (A × B)) :
    s.card ≤ (s.image Prod.fst).card * (s.image Prod.snd).card := by
  rw [← card_product]
  exact card_le_card fun p h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩

omit [Fintype A] [Fintype B] in
theorem overlap (s t : Finset (A × B)) :
    (s ∩ t).card ≤ min (s.image Prod.fst).card (t.image Prod.fst).card *
      min (s.image Prod.snd).card (t.image Prod.snd).card := by
  have aux {X : Type} (f : A × B → X) :
      ((s ∩ t).image f).card ≤ min (s.image f).card (t.image f).card :=
    le_min (card_le_card (image_mono f inter_subset_left))
      (card_le_card (image_mono f inter_subset_right))
  exact (rectangle _).trans (Nat.mul_le_mul (aux _) (aux _))

omit [Fintype B] [Fintype C] in
/-- Any three tracks with at most 32 possibilities on each pair carry
at most 164 distinct messages. The sets of track values may be larger. -/
theorem bound (s : Finset (A × B × C)) (hl : (view Prod.fst s).card ≤ 32)
    (hr : (view Prod.snd s).card ≤ 32) (hd : (s.image Prod.snd).card ≤ 32) :
    s.card ≤ 164 := by
  rw [split_card] at hl hr ⊢
  simp_rw [fiber_view] at hl hr
  have hsub (a : A) : fiber s a ⊆ s.image Prod.snd := fun p h =>
    mem_image.mpr ⟨(a,p),mem_fiber.mp h,rfl⟩
  refine accounting (fun a => (card_le_card (hsub a)).trans hd)
    hl hr (fun a => rectangle _) ?_
  intro i j
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add ((card_le_card (union_subset (hsub i) (hsub j))).trans hd)
    (overlap _ _)

end Pairs

end MathLab.FiniteInfo

