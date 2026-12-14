module

public import MathLab.InfoTracks

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs
variable {m n p u v w a g : ℕ} {b c : Fin m → ℕ}

def Side (p w a : ℕ) := 0 < a ∧ w ≤ a*p

def depth (a w : ℕ) := (w-1)/a

theorem depths (hw : 0 < w) (h : Side p w a) :
    depth a w < p ∧ a * depth a w < w ∧ w ≤ a * (depth a w + 1) := by
  have h₁ : a * depth a w ≤ w - 1 := Nat.mul_div_le _ _
  have h₂ : w - 1 < a * (depth a w + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul h.1).mp (Nat.lt_succ_self _)
  refine ⟨?_,by omega,by omega⟩
  by_contra! hh
  have := h.2.trans (Nat.mul_le_mul_left _ hh)
  omega

def Cut (b c : Fin m → ℕ) (a g : ℕ) :=
  ∀ i, (a ≤ b i ∧ g < c i) ∨ (b i ≤ a ∧ c i ≤ g)

/-- Bracket the change from large to small rectangles by the last large
and first small rectangle. The two extreme cases use the outer box and
the empty rectangle, respectively. -/
theorem bracket (hw : 0 < w) (hw' : w ≤ n*p) (h : Plan n p u v b c) :
    ∃ d e f k : ℕ, d ≤ n ∧ e ≤ p ∧ f ≤ d ∧ k ≤ e ∧
      f*k < w ∧ w ≤ d*e ∧ ∀ i,
        (d ≤ b i ∧ e ≤ c i) ∨ (b i ≤ f ∧ c i ≤ k) := by
  obtain ⟨hb,hc,hn,hp,_,_⟩ := h
  let l := univ.filter fun i => w ≤ b i*c i
  let r := univ.filter fun i => b i*c i < w
  have order : ∀ i ∈ l, ∀ j ∈ r, i ≤ j := by
    intro i hi j hj
    by_contra! e
    exact (not_lt_of_ge ((mem_filter.mp hi).2.trans
      (Nat.mul_le_mul (hb e.le) (hc e.le)))) (mem_filter.mp hj).2
  by_cases h₁ : l.Nonempty
  · let i := l.max' h₁
    have hi : i ∈ l := max'_mem _ _
    by_cases h₂ : r.Nonempty
    · let j := r.min' h₂
      have hj : j ∈ r := min'_mem _ _
      have hij := order i hi j hj
      refine ⟨b i,c i,b j,c j,hn i,hp i,hb hij,hc hij,
        (mem_filter.mp hj).2,(mem_filter.mp hi).2,?_⟩
      intro a
      rcases le_or_gt w (b a*c a) with he|he
      · have ha : a ≤ i := le_max' l a (mem_filter.mpr ⟨mem_univ _,he⟩)
        exact Or.inl ⟨hb ha,hc ha⟩
      · have ha : j ≤ a := min'_le r a (mem_filter.mpr ⟨mem_univ _,he⟩)
        exact Or.inr ⟨hb ha,hc ha⟩
    · refine ⟨b i,c i,0,0,hn i,hp i,by omega,by omega,by simpa,(mem_filter.mp hi).2,?_⟩
      intro a
      have ha : w ≤ b a*c a := le_of_not_gt (fun e => h₂ ⟨a,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
      have hi : a ≤ i := le_max' l a (mem_filter.mpr ⟨mem_univ _,ha⟩)
      exact Or.inl ⟨hb hi,hc hi⟩
  · by_cases h₂ : r.Nonempty
    · let j := r.min' h₂
      have hj : j ∈ r := min'_mem _ _
      refine ⟨n,p,b j,c j,le_rfl,le_rfl,hn j,hp j,(mem_filter.mp hj).2,hw',?_⟩
      intro a
      have ha : b a*c a < w := lt_of_not_ge (fun e => h₁ ⟨a,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
      have hj : j ≤ a := min'_le r a (mem_filter.mpr ⟨mem_univ _,ha⟩)
      exact Or.inr ⟨hb hj,hc hj⟩
    · refine ⟨n,p,0,0,le_rfl,le_rfl,by omega,by omega,by simpa,hw',?_⟩
      intro a
      rcases le_or_gt w (b a*c a) with he|he
      · exact (h₁ ⟨a,mem_filter.mpr ⟨mem_univ _,he⟩⟩).elim
      · exact (h₂ ⟨a,mem_filter.mpr ⟨mem_univ _,he⟩⟩).elim

/-- A path from the small rectangle to the large one changes a single
side by one at the crossing. The other side determines the whole cut. -/
theorem cut_exists (hw : 0 < w) (hw' : w ≤ n*p) (h : Plan n p u v b c) :
    (∃ a, a ≤ n ∧ Side p w a ∧ Cut b c a (depth a w)) ∨
    (∃ a, a ≤ p ∧ Side n w a ∧ Cut c b a (depth a w)) := by
  obtain ⟨d,e,f,k,hd,he,hf,hk,hs,hl,hb⟩ := bracket hw hw' h
  rcases lt_or_ge (d*k) w with hh|hh
  · have hd' : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hl; omega)
    have h1 : depth d w < e := (depths hw (show Side e w d from ⟨hd',hl⟩)).1
    have h2 : k ≤ depth d w := (Nat.le_div_iff_mul_le hd').mpr (by rw [Nat.mul_comm]; omega)
    refine Or.inl ⟨d,hd,⟨hd',hl.trans (Nat.mul_le_mul_left _ he)⟩,fun i => ?_⟩
    rcases hb i with ⟨r,t⟩|⟨r,t⟩
    · exact Or.inl ⟨r,h1.trans_le t⟩
    · exact Or.inr ⟨r.trans hf,t.trans h2⟩
  · have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hh; omega)
    have h1 : depth k w < d := (depths hw (show Side d w k from
      ⟨hk',hh.trans_eq (Nat.mul_comm _ _)⟩)).1
    have h2 : f ≤ depth k w := (Nat.le_div_iff_mul_le hk').mpr (by omega)
    refine Or.inr ⟨k,hk.trans he,⟨hk',hh.trans ((Nat.mul_le_mul_right k hd).trans_eq
      (Nat.mul_comm _ _))⟩,fun i => ?_⟩
    rcases hb i with ⟨r,t⟩|⟨r,t⟩
    · exact Or.inl ⟨hk.trans t,h1.trans_le r⟩
    · exact Or.inr ⟨t,r.trans h2⟩

end Pairs

end MathLab.FiniteInfo

