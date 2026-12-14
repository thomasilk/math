module

public import MathLab.InfoPayments

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs
variable {m n p u v w a g r h q : ℕ} {b c : Fin m → ℕ}

def take (q : ℕ) (s : Fin m → ℕ) (i : Fin m) : ℕ := if i.val < q then s i else 0
def next (q : ℕ) (s : Fin m → ℕ) : ℕ := if e : q < m then s ⟨q,e⟩ else 0

theorem sum_take_le (s : Fin m → ℕ) (q : ℕ) :
    (∑ i, take q s i) + next q s ≤ ∑ i, s i := by
  by_cases hh : q < m
  · let j : Fin m := ⟨q,hh⟩
    have hsub (i : Fin m) : take q s i + (if i = j then s i else 0) ≤ s i := by
      by_cases e : i = j
      · subst i
        simp [take,j]
      simp [take,e]
      split <;> omega
    have ht := sum_le_sum (s := univ) (fun i _ => hsub i)
    simpa [next,hh,j,sum_add_distrib] using ht
  · simp only [next,dite_eq_right hh,add_zero]
    exact sum_le_sum (fun i _ => by unfold take;split <;> omega)

theorem sum_first (hq : q ≤ m) (a : ℕ) :
    (∑ i : Fin m, if i.val < q then a else 0) = q * a := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right hq, smul_eq_mul]

theorem pay_top (b s : Fin m → ℕ) (hb : ∀ i, b i ≤ a) (hs : Antitone s)
    (hq : q ≤ m) (hu : (∑ i, b i) ≤ q*a+h) :
    (∑ i, b i*s i) ≤ a*(∑ i, take q s i) + h*next q s := by
  let t := next q s
  have cut₁ (i : Fin m) (e : i.val < q) : t ≤ s i := by
    unfold t next
    split
    · exact hs (Nat.le_of_lt e)
    exact Nat.zero_le _
  have cut₂ (i : Fin m) (e : ¬i.val < q) : s i ≤ t := by
    have lt : q < m := by omega
    simp only [t,next,dite_eq_left lt]
    exact hs (Nat.le_of_not_lt e)
  have point (i : Fin m) : b i*s i + (if i.val < q then a*t else 0) ≤
      a * take q s i + b i*t := by
    unfold take
    split
    · rename_i e
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (cut₁ i e)
      rw [hd]
      nlinarith only [Nat.mul_le_mul_right d (hb i)]
    · rename_i e
      simpa using Nat.mul_le_mul_left (b i) (cut₂ i e)
  have hh := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_add_distrib,sum_add_distrib,sum_first hq,← mul_sum,← sum_mul] at hh
  change _ ≤ _ + h*t
  linarith only [hh,Nat.mul_le_mul_right t hu]

/-- Once a cut is fixed, distribute the slots. Include a partial row
at position q, if present. -/
theorem by_slots {s d : Fin m → ℕ} (ha : 0 < a) (hr : r ≤ a)
    (hs : Antitone s) (hs' : ∀ i, s i ≤ g) (hb : ∀ i, b i ≤ a)
    (hb' : (∑ i, b i) ≤ u) (hv : (∑ i, (s i + d i)) ≤ v)
    (hd : ∀ i, a*d i ≤ b i) :
    (∑ i, (b i * s i + r * d i)) ≤ reward a g (rows m a u) r (extra m a u) v := by
  let q := rows m a u
  have hq : q ≤ m := rows_le .. 
  have hq' := extra_facts ha m u
  have hcap : (∑ i, b i) ≤ q*a + extra m a u := by
    rw [show q = rows m a u from rfl,hq'.1]
    exact le_min hb' ((sum_le_sum (s := univ) (fun i _ => hb i)).trans_eq (by simp))
  have cost : (∑ i, d i) ≤ q := by
    have h₁ := sum_le_sum (s := univ) (fun i _ => hd i)
    rw [← mul_sum] at h₁
    by_contra! hg
    have : a*(q+1) ≤ q*a+extra m a u :=
      ((Nat.mul_le_mul_left a hg).trans h₁).trans hcap
    rw [Nat.mul_succ,Nat.mul_comm a q] at this
    omega
  have taken : (∑ i, take q s i) ≤ q*g := by
    rw [← sum_first hq g]
    exact sum_le_sum (fun i _ => by unfold take; split <;> simp [hs' i])
  have tail : next q s ≤ g := by
    unfold next
    split
    · exact hs' _
    exact Nat.zero_le _
  have budget : (∑ i, take q s i) + (∑ i, d i) + next q s ≤ v := by
    rw [sum_add_distrib] at hv
    have := sum_take_le s q
    omega
  rw [sum_add_distrib,← mul_sum]
  refine (Nat.add_le_add_right (pay_top b s hb hs hq hcap) _).trans ?_
  rw [add_right_comm]
  exact reward_upper hr hq'.2.1.le taken cost tail budget

theorem candidate_upper (hw : 0 < w) (h : Plan n p u v b c)
    (hs : Side p w a) (he : Cut b c a (depth a w)) :
    value w b c ≤ candidate m u v w a := by
  let g := depth a w
  let s := fun i => min g (c i)
  let d := fun i => if g < c i then 1 else 0
  let x := fun i => min a (b i)
  let r := w - a*g
  have hz := depths hw hs
  have h1 : a*g < w := hz.2.1
  have h2 : w ≤ a*(g+1) := hz.2.2
  have hr : r ≤ a := by unfold r; rw [Nat.mul_succ] at h2; omega
  have hd (i : Fin m) : a*d i ≤ x i := by
    unfold x d
    rcases he i with ⟨h₁,h₂⟩|⟨_,h₂⟩
    · simp [show g < c i from h₂,min_eq_left h₁]
    · simp [not_lt_of_ge (show c i ≤ g from h₂)]
  have point (i : Fin m) : min w (b i*c i) = x i*s i + r*d i := by
    unfold x s d
    rcases he i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have hc : g < c i := h₂
      rw [min_eq_left (h2.trans (Nat.mul_le_mul h₁ hc)),min_eq_left h₁,
          min_eq_left hc.le,ite_eq_left hc,mul_one]
      unfold r
      omega
    · have hc : c i ≤ g := h₂
      simp [min_eq_right ((Nat.mul_le_mul h₁ hc).trans h1.le), min_eq_right h₁,
        min_eq_right hc,not_lt_of_ge hc]
  unfold value candidate
  simp_rw [point]
  apply by_slots hs.1 hr (fun _ _ e => min_le_min le_rfl (h.2.1 e))
    (fun _ => min_le_left _ _) (fun _ => min_le_left _ _) _ _ hd
  · exact (sum_le_sum (fun i _ => min_le_right _ (b i))).trans h.2.2.2.2.1
  · apply le_trans _ h.2.2.2.2.2
    apply sum_le_sum
    intro i _
    unfold d
    split <;> omega

end Pairs

end MathLab.FiniteInfo

