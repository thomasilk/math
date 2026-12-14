module

public import MathLab.InfoThin

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {c d : I → ℝ} {p q : Law A} {x y : A}

theorem Compatible.price_exact (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hp : Best f c p) (hq : Best f d q) (i : I) :
    c i * ((p.combine q op).map (f i)).H +
      d i * (p.prod q).cond (f i ∘ Prod.snd) (table op) =
    c i * (p.map (f i)).H + d i * (q.map (f i)).H := by
  have h := k.ordered hc hcd p q
  have ht := average_bound (p.combine q op)
    (fun b => score f d (((p.prod q).given (table op) b).map Prod.snd)) (score f d q)
    (fun _ => hq _)
  have he := (le_antisymm h (add_le_add (hp _) ht)).symm
  rw [Law.combine, ← after_simple, after, score, score, score,
    sub_add_sub_comm, sub_add_sub_comm, p.H_pair_right q k.letters, Law.combine,
    ← sum_add_distrib, ← sum_add_distrib] at he
  have hsum := (sum_eq_sum_iff_of_le (s := univ) (fun j _ =>
    p.single_price q (f j) (k.symbols j) (k.hom j) (hc j) (hcd j))).mp
    (sub_right_inj.mp he)
  exact hsum _ (mem_univ i)

/-- There is no growth even without a tie rule if every positive
price in the second list is strictly greater than the first. -/
theorem Compatible.strict_bound (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hlt : ∀ i, 0 < d i → c i < d i)
    (hp : Best f c p) (hq : Best f d q) : (p.combine q op).H ≤ p.H := by
  have he (i : I) :
      d i * (p.prod q).cond (f i ∘ Prod.snd) (table op) = d i * (q.map (f i)).H := by
    rcases ((hc i).trans (hcd i)).eq_or_lt with h | h
    · simp [← h]
    have hs := k.price_exact hc hcd hp hq i
    have ht := p.single_price q (f i) (k.symbols i) (k.hom i) (hc i) le_rfl
    suffices (q.map (f i)).H ≤ (p.prod q).cond (f i ∘ Prod.snd) (table op) by
      have hu := (p.prod q).cond_le (f i ∘ Prod.snd) (table op)
      rw [← Law.map_map, Law.snd_prod] at hu
      rw [le_antisymm hu this]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (hlt i h))
    linarith only [hs, ht]
  have h := k.ordered hc hcd p q
  have ha := le_of_add_le_add_left (h.trans (add_le_add (hp _) le_rfl))
  rw [Law.combine, ← after_simple, after, score, sum_congr rfl (fun i _ => he i)] at ha
  linarith only [ha, p.H_pair_right q k.letters]

/-- At a strict price rise the entire new outer block is inside
the old inner block, including at ties. -/
theorem Compatible.crossing (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hlt : ∀ i, 0 < d i → c i < d i) (x : A) :
    block f d x ⊆ inner f c x := by
  obtain ⟨q, hq, hx⟩ := k.wide_at d x
  have hd : ∀ i, 0 ≤ d i := fun i => (hc i).trans (hcd i)
  rw [hq.block_eq k hd hx]
  intro y hy
  apply mem_inner.mpr
  intro p hp hpx
  have he := k.constant_on ((hq.balance k hd).square k.letters)
    (k.strict_bound hc hcd hlt hp hq.best) hx hy
  rwa [Law.mem_supp, ← he, ← Law.mem_supp]

theorem Compatible.inner_subset (k : Compatible f op v) (c : I → ℝ) (x : A) :
    inner f c x ⊆ block f c x := by
  obtain ⟨p, hp, hx⟩ := k.wide_at c x
  exact fun _ hy => mem_block.mpr ⟨p, hp.best, hx, mem_inner.mp hy p hp.best hx⟩

/-- Away from a tie between different sizes, every optimizer is uniform on its block. -/
theorem Compatible.unique_at (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (h : inner f c x = block f c x) (hp : Best f c p) (hx : x ∈ p.supp) :
    p = Law.uniform (block f c x) (k.block_square hc x).ne := by
  obtain ⟨q,hq,hx'⟩ := k.thin_at c x
  have he : p.supp = block f c x := by
    ext y
    constructor
    · exact fun hy => mem_block.mpr ⟨p,hp,hx,hy⟩
    · rw [← h]
      exact fun hy => mem_inner.mp hy p hp hx
  have ha : p.supp = q.supp := he.trans (h.symm.trans (hq.inner_eq k hc hx'))
  have hf : p.Flat := by
    intro a b ha' hb'
    exact hq.equal_mass k hc (fun _ => le_rfl) hp
      (ha ▸ Law.mem_supp.mpr ha') (ha ▸ Law.mem_supp.mpr hb')
  refine hf.eq_uniform.trans ?_
  ext z
  simp only [Law.uniform, he]

end MathLab.FiniteInfo

