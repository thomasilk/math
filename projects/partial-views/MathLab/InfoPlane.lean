module

public import MathLab.InfoBase

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs

/-- Twice an overhead. A slice with 1–4 messages receives the smaller charge. -/
def fee (v : ℕ) : ℕ := if v = 0 then 0 else if v ≤ 4 then 12 else 20

def price (v : ℕ) : ℕ := 2*v + fee v

theorem price_inc {v w : ℕ} (h : v ≤ w) : price v ≤ price w := by
  unfold price fee
  split_ifs <;> omega

theorem price_cap {v : ℕ} (h : v ≤ 32) : price v ≤ 84 :=
  (price_inc h).trans (by decide)

omit [Fintype A] in
theorem count_parts (s : Finset A) (v : A → ℕ) (hv : ∀ i, v i ≤ 32) :
    ∃ d e : ℕ, (∑ i ∈ s, v i) ≤ 32*d + 4*e ∧ (∑ i ∈ s, fee (v i)) = 20*d + 12*e := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    obtain ⟨d,e,h1,h2⟩ := ih
    by_cases h : v i = 0
    · exact ⟨d,e,by rw [h,h2]; exact ⟨by simpa using h1, by simp [fee]⟩⟩
    by_cases h' : v i ≤ 4
    · refine ⟨d,e+1,?_⟩
      rw [fee, ite_eq_right h, ite_eq_left h']
      omega
    refine ⟨d+1,e,?_⟩
    rw [fee, ite_eq_right h, ite_eq_right h']
    have := hv i
    omega

theorem afford {v b c : A → ℕ} (hv : ∀ i, v i ≤ 32)
    (hb : (∑ i, b i) ≤ 32) (hc : (∑ i, c i) ≤ 32)
    {l r : ℕ} (hl : l + r = 14) (hp : ∀ i, price (v i) ≤ l * b i + r * c i) :
    (∑ i, v i) ≤ 164 := by
  have hsum := sum_le_sum (s := univ) (fun i _ => hp i)
  simp only [price, sum_add_distrib, ← mul_sum] at hsum
  have hz := add_le_add (Nat.mul_le_mul_left l hb) (Nat.mul_le_mul_left r hc)
  rw [← add_mul, hl] at hz
  obtain ⟨d,e,h1,h2⟩ := count_parts univ v hv
  have := hsum.trans hz
  by_cases hd : d ≤ 4
  · omega
  by_cases hh : d ≥ 6
  · omega
  by_cases he : e ≤ 1 <;> omega

def limit (b c w : ℕ) : ℕ := if b = 5 ∧ c = 6 ∨ b = 6 ∧ c = 5 then w else 32

theorem le_limit {b c v w : ℕ} (hv : v ≤ 32)
    (h : b = 5 ∧ c = 6 ∨ b = 6 ∧ c = 5 → v ≤ w) : v ≤ limit b c w := by
  unfold limit
  split <;> tauto

/-- No 5 by 6 or 6 by 5 slice reaches 29. Outside b+c < 12 the
linear bound is automatic. The small arithmetic is checked by reduction. -/
private theorem table :
    ∀ b c : Fin 12, price (min (b.val*c.val) (limit b.val c.val 28)) ≤ 7*b.val+7*c.val := by
  decide

theorem neutral {b c v : ℕ} (hv : v ≤ 32) (hm : v ≤ b*c)
    (h : b = 5 ∧ c = 6 ∨ b = 6 ∧ c = 5 → v ≤ 28) :
    price v ≤ 7*b + 7*c := by
  by_cases hh : 12 ≤ b+c
  · have := price_cap hv
    omega
  exact (price_inc (le_min hm (le_limit hv h))).trans (table ⟨b,by omega⟩ ⟨c,by omega⟩)

/-- A particularly full 5 by 6 slice puts a second cap on every other
slice by overlap in the plane of the third report. -/
private theorem tilted :
    ∀ b : Fin 6, ∀ c : Fin 7, ∀ r : Fin 2,
      let w := 29+r.val
      let l := 6 - 2*r.val
      price (min (b.val*c.val) (limit b.val c.val w)) ≤ l*b.val+(14-l)*c.val := by
  decide

theorem slanted {b c v w : ℕ} (hv : v ≤ 32) (hm : v ≤ b*c) (hw : w = 29 ∨ w = 30)
    (h : b = 5 ∧ c = 6 ∨ b = 6 ∧ c = 5 → v ≤ w)
    (hs : v + w ≤ 32 + min b 5 * min c 6) :
    price v ≤ (64 - 2*w)*b + (2*w - 50)*c := by
  by_cases h1 : 6 ≤ b
  · by_cases h2 : 6 ≤ c
    · have := price_cap hv
      rcases hw with rfl|rfl <;> simp only [Nat.reduceMul, Nat.reduceSub] <;> omega
    rw [min_eq_right (by omega), min_eq_left (by omega)] at hs
    unfold price fee
    rcases hw with rfl|rfl <;> simp only [Nat.reduceMul, Nat.reduceSub] <;> split_ifs <;> omega
  by_cases h2 : 7 ≤ c
  · rw [min_eq_left (by omega), min_eq_right (by omega)] at hs
    unfold price fee
    rcases hw with rfl|rfl <;> simp only [Nat.reduceMul, Nat.reduceSub] <;> split_ifs <;> omega
  apply (price_inc (le_min hm (le_limit hv h))).trans
  rcases hw with rfl|rfl
  · exact tilted ⟨b,by omega⟩ ⟨c,by omega⟩ 0
  · exact tilted ⟨b,by omega⟩ ⟨c,by omega⟩ 1

end Pairs

end MathLab.FiniteInfo

