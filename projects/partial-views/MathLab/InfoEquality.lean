module

public import MathLab.InfoBlocks
public import MathLab.InfoFunctional

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

variable {f : ∀ i, A → R i} {c : I → ℝ} {op : A → A → A} {v : ∀ i, R i → R i → R i}

theorem Compatible.sharp_functional (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (a : A) (q : ∀ i, Law (R i)) :
    ∑ x, factor f c q x ≤ Real.exp (countScore f c (block f c a)) :=
  bl_of_entropy f c q hc _ (k.block_best hc a)

theorem Compatible.attain (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) (a : A) :
    let s := block f c a
    let p := Law.uniform s (k.block_square hc a).ne
    ∑ x, factor f c (fun i => p.map (f i)) x = Real.exp (countScore f c s) := by
  have hs := k.block_square hc a
  exact le_antisymm (k.sharp_functional hc a _)
    (le_trans (le_of_eq (congrArg Real.exp (k.count_eq c hs).symm)) (bl_lower _ _ _))

theorem Compatible.marginals (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) (a : A)
    (q : ∀ i, Law (R i)) (h : ∑ x, factor f c q x = Real.exp (countScore f c (block f c a))) :
    ∃ p, Best f c p ∧ ∀ i, 0 < c i → p.map (f i) = q i := by
  have ht : 0 < ∑ x, factor f c q x := h.symm ▸ Real.exp_pos _
  let p := Law.normalize _ (factor_nonneg f c q) ht
  have hs (x : A) : 0 < p x → 0 < factor f c q x := (Law.pos_norm _ _ ht x).mp
  have he : p.H + ∑ x, p x * Real.log (factor f c q x) =
      countScore f c (block f c a) := by
    rw [Law.gibbs_eq (factor f c q) _ ht, h, Real.log_exp]
  have hp := factor_bound f c q hc p hs
  rw [he] at hp
  refine ⟨p, fun r => (k.block_best hc a r).trans hp, ?_⟩
  have heq := he.trans (le_antisymm hp (k.block_best hc a p))
  rw [weighted_log _ _ _ p hs, ← sub_eq_add_neg, score] at heq
  have hz : ∀ i, c i ≠ 0 → ∀ y, 0 < p.map (f i) y → 0 < q i y := by
    intro i hi y hy
    obtain ⟨x,rfl,hx⟩ := (p.map_pos _ _).mp hy
    exact factor_pos _ _ _ (hs x hx) i hi
  have hm (i : I) : c i * (p.map (f i)).H ≤ c i * (p.map (f i)).cross (q i) := by
    by_cases e : c i = 0
    · simp [e]
    · exact mul_le_mul_of_nonneg_left (Law.H_le_cross _ _ (hz i e)) (hc i)
  have hsum := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hm i)).mp
    (sub_right_inj.mp heq.symm)
  intro i hi
  exact Law.eq_of_H_eq_cross _ _ (hz i hi.ne') (mul_left_cancel₀ hi.ne' (hsum i (mem_univ i)))

theorem Compatible.functional_iff (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (a : A) (q : ∀ i, Law (R i)) :
    ∑ x, factor f c q x = Real.exp (countScore f c (block f c a)) ↔
    ∃ p, Best f c p ∧ ∀ i, 0 < c i → p.map (f i) = q i := by
  refine ⟨k.marginals hc a q, ?_⟩
  rintro ⟨p,hp,hq⟩
  refine le_antisymm (k.sharp_functional hc a q) ?_
  have he : factor f c (fun i => p.map (f i)) = factor f c q := by
    funext x
    refine prod_congr rfl fun i _ => ?_
    rcases (hc i).eq_or_lt with h | h
    · simp [← h]
    · simp only [hq i h]
  have h := bl_lower f c p
  rw [he] at h
  exact le_trans (Real.exp_le_exp.mpr ((k.count_eq c (k.block_square hc a)).symm.trans_le
    (hp _))) h

end MathLab.FiniteInfo

