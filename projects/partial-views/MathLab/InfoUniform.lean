module

public import MathLab.InfoCondition

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

/-- The set of letters that can occur. -/
def supp (p : Law A) : Finset A := univ.filter fun x => 0 < p x

@[simp] theorem mem_supp {p : Law A} {x : A} : x ∈ p.supp ↔ 0 < p x := by
  simp [supp]

theorem supp_nonempty (p : Law A) : p.supp.Nonempty := by
  obtain ⟨x,hx⟩ := p.some_pos
  exact ⟨x, mem_supp.mpr hx⟩

@[simp] theorem supp_map (p : Law A) (f : A → B) :
    (p.map f).supp = p.supp.image f := by
  ext b
  simp [map_pos, and_comm]

@[simp] theorem supp_prod (p : Law A) (q : Law B) :
    (p.prod q).supp = p.supp ×ˢ q.supp := by
  ext ⟨a,b⟩
  simp only [mem_supp, prod_apply, mem_product]
  constructor
  · intro h
    exact ⟨pos_of_mul_pos_left h (q.nonneg _), pos_of_mul_pos_right h (p.nonneg _)⟩
  · exact fun h => mul_pos h.1 h.2

theorem weighted_const (p : Law A) (r : A → ℝ) (k : ℝ)
    (hr : ∀ x, 0 < p x → r x = k) : ∑ x, p x * r x = k := by
  calc ∑ x, p x * r x = ∑ x, p x * k := by
        refine sum_congr rfl fun x _ => ?_
        rcases (p.nonneg x).eq_or_lt with h | h
        · simp [← h]
        · rw [hr x h]
       _ = k := by rw [← sum_mul, sum_mass, one_mul]

omit [Fintype A] in
theorem cast_card_pos {s : Finset A} (hs : s.Nonempty) : 0 < (s.card : ℝ) := by
  exact_mod_cast card_pos.mpr hs

def uniform (s : Finset A) (hs : s.Nonempty) : Law A where
  mass x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg _ := by split <;> positivity
  total := by
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (cast_card_pos hs).ne'

@[simp] theorem supp_uniform (s : Finset A) (hs : s.Nonempty) : (uniform s hs).supp = s := by
  ext x
  by_cases h : x ∈ s <;> simp [uniform, h, cast_card_pos hs]

theorem cross_uniform (p : Law A) (s : Finset A) (hs : s.Nonempty) (h : p.supp ⊆ s) :
    p.cross (uniform s hs) = Real.log s.card := by
  rw [cross, weighted_const p _ (-Real.log s.card), neg_neg]
  intro x hx
  simp [uniform, h (mem_supp.mpr hx)]

@[simp] theorem H_uniform (s : Finset A) (hs : s.Nonempty) :
    (uniform s hs).H = Real.log s.card := by
  rw [← cross_self, cross_uniform]
  simp

theorem H_le_log (p : Law A) : p.H ≤ Real.log p.supp.card := by
  rw [← cross_uniform p p.supp p.supp_nonempty (Subset.refl _)]
  apply H_le_cross
  intro x hx
  rw [← mem_supp, supp_uniform, mem_supp]
  exact hx

def Flat (p : Law A) : Prop := ∀ x y, 0 < p x → 0 < p y → p x = p y

theorem Flat.eq_uniform {p : Law A} (h : p.Flat) :
    p = uniform p.supp p.supp_nonempty := by
  obtain ⟨a, ha⟩ := p.some_pos
  have e (x : A) : p x = if x ∈ p.supp then p a else 0 := by
    split
    next hx => exact h x a (mem_supp.mp hx) ha
    next hx => exact le_antisymm (le_of_not_gt (mt mem_supp.mpr hx)) (p.nonneg x)
  have ht : (p.supp.card : ℝ) * p a = 1 := by
    simpa only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, sum_mass]
      using ((sum_congr (s₁ := univ) rfl (fun x _ => e x)).symm.trans p.sum_mass)
  have ea : p a = (p.supp.card : ℝ)⁻¹ := by
    exact mul_left_cancel₀ (cast_card_pos p.supp_nonempty).ne'
      (ht.trans (mul_inv_cancel₀ (cast_card_pos p.supp_nonempty).ne').symm)
  ext x
  rw [e x, ea]
  rfl

theorem Flat.H_eq {p : Law A} (h : p.Flat) : p.H = Real.log p.supp.card := by
  exact (congrArg Law.H h.eq_uniform).trans (H_uniform _ _)

end Law

end MathLab.FiniteInfo

