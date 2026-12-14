module

public import MathLab.InfoLatin

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

/-- All symbols in the rectangle with row and column set s. -/
def entries (op : A → A → A) (s : Finset A) : Finset A :=
  (s ×ˢ s).image (table op)

/-- A nonempty square subtable with exactly as many symbols as rows.
Its symbols need not be the input set. -/
structure Square (op : A → A → A) (s : Finset A) : Prop where
  ne : s.Nonempty
  size : (entries op s).card = s.card

variable {op : A → A → A} {s : Finset A} {p : Law A}

omit [Fintype A] in
theorem mem_entries {z : A} :
    z ∈ entries op s ↔ ∃ x ∈ s, ∃ y ∈ s, op x y = z := by
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩, hab, he⟩ := mem_image.mp hz
    exact ⟨a, (mem_product.mp hab).1, b, (mem_product.mp hab).2, he⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, h⟩

omit [Fintype A] in
theorem Square.row (h : Square op s) (l : Latin op) {x : A} (hx : x ∈ s) :
    s.image (op x) = entries op s := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_entries.mpr ⟨x, hx, y, hy, rfl⟩
  · rw [h.size, card_image_of_injective _ (l.row x)]

omit [Fintype A] in
theorem Square.col (h : Square op s) (l : Latin op) {y : A} (hy : y ∈ s) :
    s.image (fun x => op x y) = entries op s := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_entries.mpr ⟨x, hx, y, hy, rfl⟩
  · rw [h.size, card_image_of_injective _ (l.col y)]

@[simp] theorem Law.supp_mix (q : Law A) : (q.mix op).supp = entries op q.supp := by
  rw [Law.mix, Law.supp_map, Law.supp_prod]
  rfl

theorem Law.Balanced.square (b : p.Balanced op) (l : Latin op) :
    Square op p.supp := by
  obtain ⟨x, hx⟩ := p.supp_nonempty
  refine ⟨p.supp_nonempty, ?_⟩
  have e : entries op p.supp = p.supp.image (op x) := by
    ext z
    constructor
    · intro hz
      have hm : z ∈ (p.mix op).supp := by rwa [supp_mix]
      have hj : (z,x) ∈ ((p.mix op).prod p).supp := by
        rw [supp_prod]; exact mem_product.mpr ⟨hm,hx⟩
      rw [← b.left, mem_supp, map_pos] at hj
      obtain ⟨⟨a,c⟩, eq, hc⟩ := hj
      rw [← mem_supp, supp_prod] at hc
      have ea : a = x := (Prod.mk.inj eq).2
      subst a
      exact mem_image.mpr ⟨c, (mem_product.mp hc).2, (Prod.mk.inj eq).1⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact mem_entries.mpr ⟨x, hx, y, hy, rfl⟩
  rw [e, card_image_of_injective _ (l.row x)]

theorem Square.balanced (h : Square op s) (l : Latin op) :
    (Law.uniform s h.ne).Balanced op := by
  apply Law.balanced_of_mix _ l
  apply le_trans (Law.H_le_log _)
  rw [Law.supp_mix, Law.supp_uniform, h.size, Law.H_uniform]

theorem Square.map (h : Square op s) (l : Latin op) (f : A → B)
    {v : B → B → B} (lv : Latin v) (e : ∀ x y, f (op x y) = v (f x) (f y)) :
    Square v (s.image f) := by
  simpa using ((h.balanced l).map f e).square lv

theorem Square.uniform_map (h : Square op s) (l : Latin op) (f : A → B)
    {v : B → B → B} (lv : Latin v) (e : ∀ x y, f (op x y) = v (f x) (f y)) :
    ((Law.uniform s h.ne).map f).H = Real.log (s.image f).card := by
  simpa using (((h.balanced l).map f e).flat lv).H_eq

end MathLab.FiniteInfo

