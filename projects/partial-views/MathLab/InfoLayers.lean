module

public import MathLab.InfoQuantile

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

variable {p : Law A} {r : A → ℕ} {n : ℕ} {q : Fin n → A}

def Increasing (p : Law A) (r : A → ℕ) (g : A → ℝ) : Prop :=
  ∀ a ∈ p.supp, ∀ b ∈ p.supp, r a ≤ r b → g a ≤ g b

theorem peel_avg (P : A → Prop) (g h : A → ℝ) (e : ℝ)
    (he : ∀ a ∈ p.supp, g a = h a + if P a then e else 0) :
    p.avg g = p.avg h + e * p.vol P := by
  rw [avg, avg, vol, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases (p.nonneg a).eq_or_lt with ha|ha
  · simp [← ha]
  rw [he a (mem_supp.mpr ha)]
  by_cases hpa : P a <;> simp [hpa, mul_add, mul_comm e]

theorem Quantile.peel (u : p.Quantile r q) (P : A → Prop) (hP : p.Upper r P)
    (g h : A → ℝ) (e : ℝ) (he : ∀ a ∈ p.supp, g a = h a + if P a then e else 0) :
    (∑ j, g (q j)) = ∑ j, h (q j) + e * (⌊(n : ℝ) * p.vol P⌋₊ : ℝ) := by
  calc _ = ∑ j, (h (q j) + if P (q j) then e else 0) :=
          sum_congr rfl fun j _ => he _ (u.mem j)
       _ = _ := by
         rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, u.count P hP, mul_comm]

/-- A single quantile list simultaneously rounds every increasing nonnegative
function on the support. The whole sum loses less than one positive range bound. -/
theorem Quantile.bounds (u : p.Quantile r q) (g : A → ℝ) (M : ℝ)
    (h0 : ∀ a ∈ p.supp, 0 ≤ g a) (hM : ∀ a ∈ p.supp, g a ≤ M)
    (hg : p.Increasing r g) :
    (∑ j, g (q j)) ≤ n * p.avg g ∧ n * p.avg g ≤ ∑ j, g (q j) + M ∧
      (0 < M → n * p.avg g < ∑ j, g (q j) + M) := by
  let pos (w : A → ℝ) := p.supp.filter fun a => 0 < w a
  generalize hsize : (pos g).card = m
  induction m using Nat.strong_induction_on generalizing g M with
  | h m ih =>
    by_cases h : (pos g).Nonempty
    · obtain ⟨z,hz,hle⟩ := exists_min_image _ g h
      let e := g z
      have he : 0 < e := (mem_filter.mp hz).2
      have hem : e ≤ M := hM _ (mem_filter.mp hz).1
      let v := fun a => max (g a - e) 0
      have hv0 (a) (_ : a ∈ p.supp) : 0 ≤ v a := le_max_right _ _
      have hvm (a) (ha : a ∈ p.supp) : v a ≤ M-e :=
        max_le (sub_le_sub (hM a ha) le_rfl) (sub_nonneg.mpr hem)
      have hv : p.Increasing r v := fun a ha b hb hab =>
        max_le_max (sub_le_sub (hg a ha b hb hab) le_rfl) le_rfl
      have hr : pos v ⊂ pos g := by
        refine (ssubset_iff_of_subset ?_).mpr ⟨z,hz,?_⟩
        · intro a ha
          obtain ⟨ha,hp⟩ := mem_filter.mp ha
          refine mem_filter.mpr ⟨ha,?_⟩
          have h' : 0 < g a - e := lt_of_not_ge fun hn =>
            hp.not_ge (max_le hn le_rfl)
          linarith
        · simp [pos,v,e]
      have hlt := (card_lt_card hr).trans_eq hsize
      obtain ⟨h1,h2,_⟩ := ih _ hlt v (M-e) hv0 hvm hv rfl
      let P := fun a => 0 < g a
      have hP : p.Upper r P := fun a ha b hb hab hx => lt_of_lt_of_le hx (hg a ha b hb hab)
      have hd (a) (ha : a ∈ p.supp) : g a = v a + if P a then e else 0 := by
        by_cases hpa : P a
        · have hk : e ≤ g a := hle a (mem_filter.mpr ⟨ha,hpa⟩)
          simp [v,hpa,max_eq_left (sub_nonneg.mpr hk)]
        · have hk := le_antisymm (le_of_not_gt hpa) (h0 a ha)
          simp [v,hpa,hk,he.le]
      have h3 := mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (p.vol_nonneg P))) he.le
      have h4 := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((n:ℝ) * p.vol P)) he
      rw [u.peel P hP g v e hd, peel_avg P g v e hd]
      exact ⟨by linarith only [h1,h3], by linarith only [h2,h4],
        fun _ => by linarith only [h2,h4]⟩
    · have hz (a) (ha : a ∈ p.supp) : g a = 0 :=
        le_antisymm (le_of_not_gt (fun he => h ⟨a,mem_filter.mpr ⟨ha,he⟩⟩)) (h0 a ha)
      obtain ⟨x,hx⟩ := p.supp_nonempty
      have hm := (h0 x hx).trans (hM x hx)
      have he : p.avg g = 0 := p.weighted_const _ _ fun a ha => hz a (mem_supp.mpr ha)
      rw [he, sum_eq_zero (fun j _ => hz _ (u.mem j))]
      simp [hm]

end Law

end MathLab.FiniteInfo

