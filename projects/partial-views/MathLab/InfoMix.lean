module

public import MathLab.InfoOptimal

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

/-- Independent draws, with two possibly different distributions. -/
def combine (p q : Law A) (op : A → A → A) := (p.prod q).map (table op)

theorem combine_map (p q : Law A) (f : A → B) {op : A → A → A} {v : B → B → B}
    (h : ∀ a b, f (op a b) = v (f a) (f b)) :
    (p.combine q op).map f = (p.map f).combine (q.map f) v := by
  rw [combine, combine, map_map, ← map_prod, map_map]
  exact congrArg (p.prod q).map (funext fun z => h z.1 z.2)

variable {op : A → A → A}

theorem H_pair_left (p q : Law A) (l : Latin op) :
    p.H + q.H = (p.combine q op).H + (p.prod q).cond Prod.fst (table op) := by
  rw [← H_prod, ← H_inj (p.prod q) l.keep_left, chain]
  rfl

theorem H_pair_right (p q : Law A) (l : Latin op) :
    p.H + q.H = (p.combine q op).H + (p.prod q).cond Prod.snd (table op) := by
  rw [← H_prod, ← H_inj (p.prod q) l.keep_right, chain]
  rfl

theorem left_le_H (p q : Law A) (l : Latin op) : p.H ≤ (p.combine q op).H := by
  have k := (p.prod q).cond_le Prod.snd (table op)
  rw [snd_prod] at k
  linarith [p.H_pair_right q l]

theorem right_le_H (p q : Law A) (l : Latin op) : q.H ≤ (p.combine q op).H := by
  have k := (p.prod q).cond_le Prod.fst (table op)
  rw [fst_prod] at k
  linarith [p.H_pair_left q l]

/-- Equality forces the same translated law for each possible second letter. -/
theorem right_equal (p q : Law A) (l : Latin op) (h : (p.combine q op).H ≤ p.H)
    {y : A} (hy : 0 < q y) : p.map (fun x => op x y) = p.combine q op := by
  have e := p.H_pair_right q l
  rw [le_antisymm h (p.left_le_H q l)] at e
  have k := (p.prod q).indep_of_eq Prod.snd (table op)
    (by rw [snd_prod]; exact (add_left_cancel e).symm)
  rw [snd_prod] at k
  ext z
  obtain ⟨x, rfl⟩ := (l.col y).bijective_of_finite.surjective z
  rw [map_inj _ (l.col y)]
  have a := (p.prod q).map_inj l.keep_right (x,y)
  rw [k] at a
  exact mul_right_cancel₀ hy.ne' a.symm

theorem left_equal (p q : Law A) (l : Latin op) (h : (p.combine q op).H ≤ q.H)
    {x : A} (hx : 0 < p x) : q.map (op x) = p.combine q op := by
  have e := p.H_pair_left q l
  rw [le_antisymm h (p.right_le_H q l)] at e
  have k := (p.prod q).indep_of_eq Prod.fst (table op)
    (by rw [fst_prod]; exact add_right_cancel ((add_comm q.H _).symm.trans e.symm))
  rw [fst_prod] at k
  ext z
  obtain ⟨y, rfl⟩ := (l.row x).bijective_of_finite.surjective z
  rw [map_inj _ (l.row x)]
  have a := (p.prod q).map_inj l.keep_left (x,y)
  rw [k] at a
  exact mul_right_cancel₀ hx.ne' ((mul_comm (q y) (p x)).trans a.symm)

theorem seen_mix (p q : Law A) (g : A → B) {r : B → B → B} (l : Latin r)
    (e : ∀ a b, g (op a b) = r (g a) (g b)) :
    ((p.prod q).map (fun z => (g (table op z), (g ∘ Prod.snd) z))).H =
      (p.map g).H + (q.map g).H := by
  rw [← Law.H_prod, ← Law.H_inj ((p.map g).prod (q.map g)) l.keep_right,
    ← Law.map_prod, Law.map_map]
  apply congrArg Law.H
  exact congrArg (p.prod q).map (funext fun z => Prod.ext (e z.1 z.2) rfl)

theorem single_price (p q : Law A) (g : A → B) {r : B → B → B} (l : Latin r)
    (e : ∀ a b, g (op a b) = r (g a) (g b)) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    c * ((p.combine q op).map g).H + d * (p.prod q).cond (g ∘ Prod.snd) (table op) ≤
    c * (p.map g).H + d * (q.map g).H := by
  have h1 := p.seen_mix q g l e
  rw [chain] at h1
  have h2 := (p.prod q).cond_le_coarse (g ∘ Prod.snd) (table op) g
  have h3 := (p.prod q).cond_le (g ∘ Prod.snd) (table op)
  rw [← map_map, snd_prod] at h3
  have h4 : ((p.combine q op).map g).H + (p.prod q).cond (g ∘ Prod.snd) (table op)
      ≤ (p.map g).H + (q.map g).H := by
    rw [combine, map_map, ← h1]
    exact add_le_add le_rfl h2
  linarith only [mul_le_mul_of_nonneg_left h4 hc,
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hcd)]

end Law

end MathLab.FiniteInfo

