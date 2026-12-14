module

public import MathLab.InfoAllocate

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs
variable {m n p u v w a g r h q : ℕ} {b c : Fin m → ℕ}

/-- q full rows, followed by a partial row if there is room. -/
def fill (m q a h : ℕ) (i : Fin m) : ℕ :=
  (if i.val < q then a else 0) + if i.val = q then h else 0

theorem fill_anti (m q : ℕ) (he : h ≤ a) : Antitone (fill m q a h) := by
  intro i j e
  unfold fill
  split_ifs <;> omega

theorem fill_le (q : ℕ) (hh : h ≤ a) (i : Fin m) : fill m q a h i ≤ a := by
  unfold fill
  split_ifs <;> omega

theorem sum_fill (hq : q ≤ m) (a h : ℕ) :
    (∑ i, fill m q a h i) = q*a + if q < m then h else 0 := by
  unfold fill
  rw [sum_add_distrib, sum_first hq]
  by_cases he : q < m
  · have e (i : Fin m) : i.val = q ↔ i = ⟨q,he⟩ := by rw [Fin.ext_iff]
    simp [e,he]
  · have e (i : Fin m) : i.val ≠ q := by omega
    simp [e,he]

theorem packed {x q a : ℕ} (hx : x ≤ q*a) (hq : q ≤ m) :
    ∃ c : Fin m → ℕ, Antitone c ∧ (∀ i, c i ≤ a) ∧ (∑ i, c i) = x ∧
      ∀ i, q ≤ i.val → c i = 0 := by
  by_cases ha : a = 0
  · have h₀ : x = 0 := by simpa [ha] using hx
    exact ⟨fun _ => 0,fun _ _ _ => le_rfl,fun _ => Nat.zero_le _,by simp [h₀],fun _ _ => rfl⟩
  have hpos := Nat.pos_of_ne_zero ha
  let k := x/a
  let h := x - k*a
  have hlt : k ≤ q := Nat.le_of_not_gt fun he => by
    have h₁ : k*a ≤ x := Nat.div_mul_le_self _ _
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right he hpos) (h₁.trans hx)
  have hlo : k*a ≤ x := Nat.div_mul_le_self _ _
  have hup : x < (k+1)*a := (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self k)
  rw [Nat.succ_mul] at hup
  have hh : h < a := by unfold h; omega
  have hq₀ : k = q → h = 0 := by intro e; unfold h; rw [e];omega
  refine ⟨fill m k a h,fill_anti _ _ hh.le,fill_le _ hh.le,?_,?_⟩
  · rw [sum_fill (hlt.trans hq)]
    unfold h
    split <;> omega
  · intro i hi
    unfold fill
    split_ifs <;> omega

theorem narrow (hw : a*g < w) (ha : a ≤ n) (hg : g ≤ p)
    (hq : q ≤ m) (hu : q*a ≤ u) (hv : v ≤ q*g) :
    ∃ b c : Fin m → ℕ, Plan n p u v b c ∧ value w b c = a*v := by
  obtain ⟨c,hc,hg',he,hz⟩ := packed hv hq
  let b := fill m q a 0
  have hl (i) : b i ≤ a := fill_le q (Nat.zero_le _) i
  refine ⟨b,c,⟨fill_anti _ _ (Nat.zero_le _),hc, fun i => (hl i).trans ha,
    fun i => (hg' i).trans hg,?_,he.le⟩,?_⟩
  · simpa [b,sum_fill hq] using hu
  · unfold value
    rw [← he, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [min_eq_right ((Nat.mul_le_mul (hl i) (hg' i)).trans hw.le)]
    rcases lt_or_ge i.val q with hh|hh
    · simp [b,fill,hh]
    · simp [hz i hh]

theorem stack {l t : ℕ} (hw : a*g < w) (hw' : w ≤ a*(g+1)) (ha : a ≤ n)
    (hg : g < p) (hq : q ≤ m) (hl : l ≤ q) (ht : t ≤ g)
    (hh : h ≤ a) (h₀ : q = m → h = 0)
    (hu : q*a+h ≤ u) (hv : q*g + l + t ≤ v) :
    ∃ b c : Fin m → ℕ, Plan n p u v b c ∧
      value w b c = a*(q*g) + (w-a*g)*l + h*t := by
  let b := fill m q a h
  let c := fun i => fill m q g t i + fill m l 1 0 i
  refine ⟨b,c,⟨fill_anti _ _ hh,?_,fun i => (fill_le q hh i).trans ha,?_,?_,?_⟩,?_⟩
  · exact fun _ _ e => Nat.add_le_add (fill_anti m q ht e)
      (fill_anti m l (Nat.zero_le 1) e)
  · exact fun i => (Nat.add_le_add (fill_le q ht i) (fill_le l (Nat.zero_le 1) i)).trans hg
  · unfold b
    rw [sum_fill hq]
    split <;> omega
  · unfold c
    rw [sum_add_distrib, sum_fill hq, sum_fill (hl.trans hq)]
    simp only [mul_one, ite_self]
    split <;> omega
  have he (i : Fin m) : min w (b i*c i) =
      fill m q (a*g) (h*t) i + fill m l (w-a*g) 0 i := by
    rcases lt_or_ge i.val q with hi|hi
    · rcases lt_or_ge i.val l with hj|hj
      · simp [b,c,fill,hi,hi.ne,hj,hj.ne,min_eq_left hw']
        omega
      · simp [b,c,fill,hi,hi.ne,not_lt_of_ge hj,min_eq_right hw.le]
    · have hj : l ≤ i.val := hl.trans hi
      rcases hi.eq_or_lt with he|he
      · simp [b,c,fill,not_lt_of_ge hl,he.symm,
          min_eq_right ((Nat.mul_le_mul hh ht).trans hw.le)]
      · simp [b,c,fill,not_lt_of_ge hi,not_lt_of_ge hj,he.ne']
  unfold value
  simp_rw [he]
  rw [sum_add_distrib,sum_fill hq,sum_fill (hl.trans hq)]
  simp only [ite_self]
  by_cases e : q < m
  · rw [ite_eq_left e]
    ring
  · have hz := h₀ (by omega)
    rw [ite_eq_right e,hz]
    ring

theorem candidate_lower (hw : 0 < w) (ha : a ≤ n) (hs : Side p w a) (m u v : ℕ) :
    ∃ b c : Fin m → ℕ, Plan n p u v b c ∧ value w b c = candidate m u v w a := by
  obtain ⟨hg,h₁,h₂⟩ := depths hw hs
  obtain ⟨hu,hh,he⟩ := extra_facts hs.1 m u
  have hle := hu.le.trans (min_le_left _ _)
  unfold candidate
  rcases le_total v (rows m a u * depth a w) with h|h
  · rw [reward_low h]
    exact narrow h₁ ha hg.le (rows_le ..) ((Nat.le_add_right ..).trans hle) h
  · obtain ⟨l,t,hl,ht,hv,hr⟩ := reward_parts h a (w-a * depth a w) (extra m a u)
    rw [hr]
    exact stack h₁ h₂ ha hg (rows_le ..) hl ht hh.le he hle hv

end Pairs

end MathLab.FiniteInfo

