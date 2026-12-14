module

public import MathLab.InfoBlocks

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

/-- A best law of least input entropy among ties. -/
structure Thin (f : ∀ i, A → R i) (c : I → ℝ) (p : Law A) : Prop where
  best : Best f c p
  smallest : ∀ q, Best f c q → p.H ≤ q.H

/-- Letters forced to occur together in every best law containing x. -/
def inner (f : ∀ i, A → R i) (c : I → ℝ) (x : A) : Finset A :=
  univ.filter fun y => ∀ p, Best f c p → x ∈ p.supp → y ∈ p.supp

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {c d : I → ℝ} {p q : Law A} {x y : A}

@[simp] theorem mem_inner :
    y ∈ inner f c x ↔ ∀ p, Best f c p → x ∈ p.supp → y ∈ p.supp := by
  simp [inner]

theorem exists_thin [Nonempty A] (f : ∀ i, A → R i) (c : I → ℝ) : ∃ p, Thin f c p := by
  obtain ⟨p,hp⟩ := exists_wide f c
  have hc := Law.simplex.inter_right (isClosed_le
    (continuous_const (y := score f c p)) (continuous_score f c))
  obtain ⟨q,hq,hmin⟩ := hc.exists_isMinOn
    ⟨p, Set.mem_univ _, le_rfl⟩ Law.continuous_H.continuousOn
  exact ⟨q, fun r => (hp.best r).trans hq.2, fun r hr => hmin ⟨Set.mem_univ r, hr _⟩⟩

theorem Compatible.thin_at (k : Compatible f op v) (c : I → ℝ) (x : A) :
    ∃ p, Thin f c p ∧ x ∈ p.supp := by
  let _ : Nonempty A := ⟨x⟩
  obtain ⟨p, hp⟩ := exists_thin f c
  obtain ⟨a, ha⟩ := p.supp_nonempty
  obtain ⟨b, hb⟩ := (k.letters.col a).bijective_of_finite.surjective x
  have es : score f c (p.map (op b)) = score f c p := by
    rw [score, score, Law.H_inj _ (k.letters.row b)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have er : f i ∘ op b = v i (f i b) ∘ f i := funext (k.hom i b)
    rw [Law.map_map, er, ← Law.map_map, Law.H_inj _ ((k.symbols i).row _)]
  refine ⟨p.map (op b), ⟨fun r => (hp.best r).trans_eq es.symm, fun r hr =>
    (Law.H_inj _ (k.letters.row b)).trans_le (hp.smallest r hr)⟩, ?_⟩
  rw [Law.supp_map]
  exact mem_image.mpr ⟨a, ha, hb⟩

/-- At optimality every positive-probability conditional law is also best. -/
theorem Compatible.post_best (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hp : Best f c p) (hq : Best f d q)
    (u : A) (hu : 0 < p.combine q op u) :
    Best f d (((p.prod q).given (table op) u).map Prod.snd) := by
  let r := fun b => ((p.prod q).given (table op) b).map Prod.snd
  have h1 := k.ordered hc hcd p q
  have h2 : score f d q ≤ ∑ b, p.combine q op b * score f d (r b) :=
    le_of_add_le_add_left (h1.trans (add_le_add (hp _) le_rfl))
  have he := le_antisymm (average_bound (p.combine q op)
    (fun b => score f d (r b)) (score f d q) (fun _ => hq _)) h2
  have hsum : (∑ b, p.combine q op b * score f d (r b)) =
      ∑ b, p.combine q op b * score f d q := by
    rw [he, ← sum_mul, Law.sum_mass, one_mul]
  have hu' := (sum_eq_sum_iff_of_le (s := univ)
    (fun b _ => mul_le_mul_of_nonneg_left (hq (r b)) ((p.combine q op).nonneg b))).mp hsum u (mem_univ u)
  exact fun t => (hq t).trans_eq (mul_left_cancel₀ hu.ne' hu').symm

theorem Thin.no_growth (hq : Thin f d q) (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hp : Best f c p) : (p.combine q op).H ≤ p.H := by
  have ht : q.H ≤ (p.prod q).cond Prod.snd (table op) := by
    calc q.H = ∑ b, p.combine q op b * q.H := by rw [← sum_mul, Law.sum_mass, one_mul]
         _ ≤ (p.prod q).cond Prod.snd (table op) := by
           refine sum_le_sum fun b _ => ?_
           rcases ((p.combine q op).nonneg b).eq_or_lt with h | h
           · change p.combine q op b * _ ≤ p.combine q op b * _
             simp [← h]
           · exact mul_le_mul_of_nonneg_left
               (hq.smallest _ (k.post_best hc hcd hp hq.best b h)) h.le
  linarith [p.H_pair_right q k.letters]

theorem Thin.balance (hq : Thin f d q) (k : Compatible f op v) (hd : ∀ i, 0 ≤ d i) :
    q.Balanced op :=
  q.balanced_of_mix k.letters (hq.no_growth k hd (fun _ => le_rfl) hq.best)

omit [Fintype I] [∀ i, Fintype (R i)] in
theorem Compatible.constant_on (k : Compatible f op v)
    (hs : Square op q.supp) (h : (p.combine q op).H ≤ p.H)
    (hx : x ∈ q.supp) (hy : y ∈ q.supp) : p x = p y := by
  have he := (hs.row k.letters hx).trans (hs.row k.letters hy).symm
  have hxy : op x x ∈ q.supp.image (op y) := by
    rw [← he]
    exact mem_image.mpr ⟨_,hx,rfl⟩
  obtain ⟨w, hw, ew⟩ := mem_image.mp hxy
  have em := (p.right_equal q k.letters h (Law.mem_supp.mp hx)).trans
    (p.right_equal q k.letters h (Law.mem_supp.mp hw)).symm
  have hm := congrArg (fun r : Law A => r (op x x)) em
  change (p.map (fun z => op z x)) (op x x) = (p.map (fun z => op z w)) (op x x) at hm
  rw [Law.map_inj p (k.letters.col x) x, ← ew, Law.map_inj p (k.letters.col w) y] at hm
  exact hm

theorem Thin.equal_mass (hq : Thin f d q) (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hp : Best f c p) (hx : x ∈ q.supp) (hy : y ∈ q.supp) :
    p x = p y :=
  k.constant_on ((hq.balance k (fun i => (hc i).trans (hcd i))).square k.letters)
    (hq.no_growth k hc hcd hp) hx hy

theorem Thin.inner_eq (hq : Thin f c q) (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hx : x ∈ q.supp) : inner f c x = q.supp := by
  ext y
  rw [mem_inner]
  constructor
  · exact fun h => h q hq.best hx
  · intro hy r hr hx'
    rwa [Law.mem_supp, ← hq.equal_mass k hc (fun _ => le_rfl) hr hx hy, ← Law.mem_supp]

theorem Compatible.inner_refine (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (x : A) : inner f d x ⊆ inner f c x := by
  obtain ⟨q,hq,hx⟩ := k.thin_at d x
  rw [hq.inner_eq k (fun i => (hc i).trans (hcd i)) hx]
  intro y hy
  apply mem_inner.mpr
  intro r hr hx'
  rwa [Law.mem_supp, ← hq.equal_mass k hc hcd hr hx hy, ← Law.mem_supp]

end MathLab.FiniteInfo

