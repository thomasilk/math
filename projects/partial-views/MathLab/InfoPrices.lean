module

public import MathLab.InfoMix

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

/-- A best law for a given family of measurements and prices. -/
def Best (f : ∀ i, A → R i) (c : I → ℝ) (p : Law A) : Prop :=
  ∀ q, score f c q ≤ score f c p

/-- A best law of greatest input entropy among ties. -/
structure Wide (f : ∀ i, A → R i) (c : I → ℝ) (p : Law A) : Prop where
  best : Best f c p
  largest : ∀ q, Best f c q → q.H ≤ p.H

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {c d : I → ℝ} {p q : Law A}

theorem exists_wide [Nonempty A] (f : ∀ i, A → R i) (c : I → ℝ) : ∃ p, Wide f c p := by
  obtain ⟨p,h,e⟩ := Law.tie_break (continuous_score f c)
  exact ⟨p, h, fun q hq => e q (hq _)⟩

/-- Mixing at ordered prices assigns the combined signal the lower prices.
The conditional remainder is charged the higher prices. -/
theorem Compatible.ordered (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (p q : Law A) :
    score f c p + score f d q ≤ score f c (p.combine q op) +
      ∑ b, (p.combine q op) b * score f d (((p.prod q).given (table op) b).map Prod.snd) := by
  rw [Law.combine, ← after_simple, after, score, score, score,
    sub_add_sub_comm, sub_add_sub_comm, p.H_pair_right q k.letters, Law.combine,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sub_le_sub_left
  exact sum_le_sum fun i _ =>
    p.single_price q (f i) (k.symbols i) (k.hom i) (hc i) (hcd i)

theorem Compatible.ordered_best (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hp : Best f c p) (hq : Best f d q) :
    Best f c (p.combine q op) := by
  have h := k.ordered hc hcd p q
  have ht := average_bound (p.combine q op)
    (fun b => score f d (((p.prod q).given (table op) b).map Prod.snd)) (score f d q)
    (fun _ => hq _)
  intro r
  exact (hp r).trans (le_of_add_le_add_right (h.trans (add_le_add le_rfl ht)))

theorem Wide.balance (hp : Wide f c p) (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) :
    p.Balanced op :=
  p.balanced_of_mix k.letters (hp.largest _ (k.ordered_best hc (fun _ => le_rfl) hp.best hp.best))

theorem Wide.equal_cols (hp : Wide f c p) (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hq : Best f d q) {x y : A} (hx : x ∈ q.supp) (hy : y ∈ q.supp) :
    p.supp.image (fun z => op z x) = p.supp.image (fun z => op z y) := by
  have h := hp.largest _ (k.ordered_best hc hcd hp.best hq)
  have e := (p.right_equal q k.letters h (Law.mem_supp.mp hx)).trans
    (p.right_equal q k.letters h (Law.mem_supp.mp hy)).symm
  simpa only [Law.supp_map] using congrArg Law.supp e

/-- Raising any prices cannot take a best law across an old boundary. -/
theorem Wide.contain (hp : Wide f c p) (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hcd : ∀ i, c i ≤ d i) (hq : Best f d q) {x : A}
    (hx : x ∈ p.supp) (hx' : x ∈ q.supp) : q.supp ⊆ p.supp := by
  have hs := (hp.balance k hc).square k.letters
  intro y hy
  have e : p.supp.image (op x) = p.supp.image (fun z => op z y) :=
    (hs.row k.letters hx).trans ((hs.col k.letters hx).symm.trans (hp.equal_cols k hc hcd hq hx' hy))
  have hxy : op x y ∈ p.supp.image (op x) := by
    rw [e]
    exact mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨z, hz, he⟩ := mem_image.mp hxy
  rwa [← k.letters.row x he]

theorem Wide.same (hp : Wide f c p) (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (hq : Wide f c q) {x : A} (hx : x ∈ p.supp) (hx' : x ∈ q.supp) :
    p.supp = q.supp :=
  Subset.antisymm (hq.contain k hc (fun _ => le_rfl) hp.best hx' hx)
    (hp.contain k hc (fun _ => le_rfl) hq.best hx hx')

end MathLab.FiniteInfo

