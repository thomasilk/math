module

public import MathLab.InfoPrices

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

/-- Belonging to the same block means occurring together under some best law.
The definition uses only the measurements and prices. -/
def block (f : ∀ i, A → R i) (c : I → ℝ) (x : A) : Finset A :=
  univ.filter fun y => ∃ p, Best f c p ∧ x ∈ p.supp ∧ y ∈ p.supp

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {c d : I → ℝ} {p q : Law A} {x y z : A}

@[simp] theorem mem_block :
    y ∈ block f c x ↔ ∃ p, Best f c p ∧ x ∈ p.supp ∧ y ∈ p.supp := by
  simp [block]

theorem Wide.map (hp : Wide f c p) (t : A → A) (j : Injective t)
    (u : ∀ i, R i → R i) (ju : ∀ i, Injective (u i))
    (e : ∀ i a, f i (t a) = u i (f i a)) : Wide f c (p.map t) := by
  have es : score f c (p.map t) = score f c p := by
    rw [score, score, Law.H_inj _ j]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have er : f i ∘ t = u i ∘ f i := funext (e i)
    rw [Law.map_map, er, ← Law.map_map, Law.H_inj _ (ju i)]
  exact ⟨fun r => (hp.best r).trans_eq es.symm, fun r hr =>
    (hp.largest _ hr).trans_eq (Law.H_inj _ j).symm⟩

theorem Wide.shift_row (hp : Wide f c p) (k : Compatible f op v) (a : A) :
    Wide f c (p.map (op a)) :=
  hp.map _ (k.letters.row a) (fun i => v i (f i a))
    (fun i => (k.symbols i).row _) (fun i => k.hom i a)

theorem Wide.shift_col (hp : Wide f c p) (k : Compatible f op v) (a : A) :
    Wide f c (p.map (fun w => op w a)) :=
  hp.map _ (k.letters.col a) (fun i w => v i w (f i a))
    (fun i => (k.symbols i).col _) (fun i w => k.hom i w a)

theorem Compatible.wide_at (k : Compatible f op v) (c : I → ℝ) (x : A) :
    ∃ p, Wide f c p ∧ x ∈ p.supp := by
  let _ : Nonempty A := ⟨x⟩
  obtain ⟨p, hp⟩ := exists_wide f c
  obtain ⟨a, ha⟩ := p.supp_nonempty
  obtain ⟨b, hb⟩ := (k.letters.col a).bijective_of_finite.surjective x
  refine ⟨_, hp.shift_row k b, ?_⟩
  rw [Law.supp_map]
  exact mem_image.mpr ⟨a, ha, hb⟩

theorem Wide.block_eq (hp : Wide f c p) (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hx : x ∈ p.supp) : block f c x = p.supp := by
  ext y
  rw [mem_block]
  constructor
  · rintro ⟨q, hq, hx', hy⟩
    exact hp.contain k hc (fun _ => le_rfl) hq hx hx' hy
  · exact fun hy => ⟨p, hp.best, hx, hy⟩

theorem Compatible.self (k : Compatible f op v) (c : I → ℝ) (x : A) :
    x ∈ block f c x := by
  obtain ⟨p, hp, hx⟩ := k.wide_at c x
  exact mem_block.mpr ⟨p, hp.best, hx, hx⟩

theorem Compatible.eq_block (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (h : y ∈ block f c x) : block f c y = block f c x := by
  obtain ⟨p, hp, hx⟩ := k.wide_at c x
  rw [hp.block_eq k hc hx] at h ⊢
  exact hp.block_eq k hc h

theorem Compatible.refine (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (x : A) : block f d x ⊆ block f c x := by
  obtain ⟨p, hp, hx⟩ := k.wide_at c x
  rw [hp.block_eq k hc hx]
  intro y hy
  obtain ⟨q, hq, hx', hy'⟩ := mem_block.mp hy
  exact hp.contain k hc hcd hq hx hx' hy'

theorem Compatible.block_row (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) (a x : A) :
    block f c (op a x) = (block f c x).image (op a) := by
  obtain ⟨p, hp, hx⟩ := k.wide_at c x
  have ha : op a x ∈ (p.map (op a)).supp := by
    rw [Law.supp_map]
    exact mem_image.mpr ⟨x,hx,rfl⟩
  rw [(hp.shift_row k a).block_eq k hc ha, hp.block_eq k hc hx, Law.supp_map]

theorem Compatible.block_col (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) (a x : A) :
    block f c (op x a) = (block f c x).image fun y => op y a := by
  obtain ⟨p, hp, hx⟩ := k.wide_at c x
  have ha : op x a ∈ (p.map (fun y => op y a)).supp := by
    rw [Law.supp_map]
    exact mem_image.mpr ⟨x,hx,rfl⟩
  rw [(hp.shift_col k a).block_eq k hc ha, hp.block_eq k hc hx, Law.supp_map]

theorem Compatible.card_block (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) (x y : A) :
    (block f c x).card = (block f c y).card := by
  obtain ⟨a, rfl⟩ := (k.letters.col y).bijective_of_finite.surjective x
  rw [k.block_row hc a y, card_image_of_injective _ (k.letters.row a)]

theorem Compatible.block_square (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) (x : A) :
    Square op (block f c x) := by
  obtain ⟨p, hp, hx⟩ := k.wide_at c x
  rw [hp.block_eq k hc hx]
  exact (hp.balance k hc).square k.letters

/-- The block through any chosen letter realizes the sharp constant. -/
theorem Compatible.block_best (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (x : A) (q : Law A) : score f c q ≤ countScore f c (block f c x) := by
  obtain ⟨p, hp, hx⟩ := k.wide_at c x
  rw [hp.block_eq k hc hx]
  have hb := hp.balance k hc
  exact (hp.best q).trans_eq ((congrArg (score f c) (hb.flat k.letters).eq_uniform).trans
    (k.count_eq c (hb.square k.letters)))


theorem Compatible.congr (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    {x' y' : A} (hx : x' ∈ block f c x) (hy : y' ∈ block f c y) :
    op x' y' ∈ block f c (op x y) := by
  have ha : op x' y ∈ block f c (op x y) := by
    rw [k.block_col hc]
    exact mem_image.mpr ⟨_, hx, rfl⟩
  rw [← k.eq_block hc ha, k.block_row hc]
  exact mem_image.mpr ⟨_, hy, rfl⟩

theorem Compatible.disjoint (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (h : y ∉ block f c x) : Disjoint (block f c x) (block f c y) := by
  apply disjoint_left.mpr
  intro z hx hy
  apply h
  rw [← k.eq_block hc hx, k.eq_block hc hy]
  exact k.self c y

/-- Each strict refinement reduces the block size by at least a factor of two. -/
theorem Compatible.half (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (x : A) (h : block f d x ⊂ block f c x) :
    2 * (block f d x).card ≤ (block f c x).card := by
  obtain ⟨y, hy, hy'⟩ := exists_of_ssubset h
  have hd := k.disjoint (fun i => (hc i).trans (hcd i)) hy'
  have he : block f d y ⊆ block f c x := by
    rw [← k.eq_block hc hy]
    exact k.refine hc hcd y
  have hb := card_le_card (union_subset (k.refine hc hcd x) he)
  rwa [card_union_of_disjoint hd, k.card_block (fun i => (hc i).trans (hcd i)) y x,
    ← two_mul] at hb

end MathLab.FiniteInfo

