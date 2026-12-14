import MathLab.PoleMultiplicity

/-! Encode an unordered finite list of nonzero complex numbers, retaining all repetitions. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

def index (L : Multiset ℂ) : ℂ[X] := (L.map (fun b => 1-C b*X)).prod

theorem index_cons (L : Multiset ℂ) (b : ℂ) :
    index (b ::ₘ L) = (1 - C b * X) * index L := by simp [index]

theorem index_zero (L : Multiset ℂ) : (index L).eval 0 = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [index]
  | cons b L ih => simp [index_cons,ih]

theorem norm_ne {p : ℂ[X]} (hp : p.eval 0 = 1) : p ≠ 0 :=
  fun h => by simp [h] at hp

theorem index_roots (L : Multiset ℂ) (hL : (0:ℂ) ∉ L) :
    (index L).roots = L.map Inv.inv := by
  induction L using Multiset.induction_on with
  | empty => simp [index]
  | cons b L ih =>
    have hb : b ≠ 0 := fun h => hL (by simp [h])
    have hn := norm_ne (index_zero (b ::ₘ L))
    rw [index_cons] at hn ⊢
    rw [roots_mul hn,ih (fun h => hL (Multiset.mem_cons_of_mem h))]
    have he : 1 - C b * X = C (-b) * (X-C b⁻¹) := by
      rw [map_neg,neg_mul,mul_sub,← map_mul,mul_inv_cancel₀ hb,map_one,neg_sub]
    rw [he,roots_C_mul _ (neg_ne_zero.mpr hb),roots_X_sub_C]
    simp

theorem count_inv (L : Multiset ℂ) (b : ℂ) :
    (L.map Inv.inv).count b⁻¹ = L.count b := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons c L ih =>
    rw [Multiset.map_cons]
    by_cases h : b = c
    · subst c
      rw [Multiset.count_cons_self,ih,Multiset.count_cons_self]
    rw [Multiset.count_cons_of_ne (mt inv_injective.eq_iff.mp h),
        Multiset.count_cons_of_ne h,ih]

theorem index_degree (L : Multiset ℂ) (hL : (0:ℂ) ∉ L) :
    (index L).natDegree = L.card := by
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots,index_roots L hL,Multiset.card_map]

theorem index_mult (L : Multiset ℂ) (hL : (0:ℂ) ∉ L) (b : ℂ) :
    rootMultiplicity b⁻¹ (index L) = L.count b := by
  rw [← count_roots,index_roots L hL,count_inv]

theorem norm_ext {p q : ℂ[X]} (hp : p.eval 0 = 1) (hq : q.eval 0 = 1)
    (he : ∀ b : ℂ, b ≠ 0 → rootMultiplicity b⁻¹ p = rootMultiplicity b⁻¹ q) : p = q := by
  have hr : p.roots = q.roots := by
    apply Multiset.ext.mpr
    intro a
    rw [count_roots,count_roots]
    by_cases ha : a = 0
    · subst a
      rw [rootMultiplicity_eq_zero (p:=p) (by rw [IsRoot.def,hp];exact one_ne_zero),
        rootMultiplicity_eq_zero (p:=q) (by rw [IsRoot.def,hq];exact one_ne_zero)]
    simpa only [inv_inv] using he a⁻¹ (inv_ne_zero ha)
  have he1 := (IsAlgClosed.splits p).eq_prod_roots
  have he2 := (IsAlgClosed.splits q).eq_prod_roots
  rw [hr] at he1
  let r := (q.roots.map (fun a => X-C a)).prod
  have h1 : p.leadingCoeff * r.eval 0 = 1 := by
    have hh := congrArg (fun w : ℂ[X] => w.eval 0) he1
    simp only [hp,eval_mul,eval_C] at hh
    exact hh.symm
  have h2 : q.leadingCoeff * r.eval 0 = 1 := by
    have hh := congrArg (fun w : ℂ[X] => w.eval 0) he2
    simp only [hq,eval_mul,eval_C] at hh
    exact hh.symm
  have hn : r.eval 0 ≠ 0 := by intro h; simp [h] at h1
  have hl := mul_right_cancel₀ hn (h1.trans h2.symm)
  exact he1.trans (by rw [hl,← he2])

end MathLab.Pole
