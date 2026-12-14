module

public import MathLab.InfoMinimax

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

def vol (p : Law A) (P : A → Prop) : ℝ := ∑ a, if P a then p a else 0

theorem vol_nonneg (p : Law A) (P : A → Prop) : 0 ≤ p.vol P :=
  sum_nonneg fun a _ => by split <;> simp [p.nonneg]

theorem vol_mono (p : Law A) {P Q : A → Prop} (h : ∀ a ∈ p.supp, P a → Q a) :
    p.vol P ≤ p.vol Q := by
  refine sum_le_sum fun a _ => ?_
  rcases (p.nonneg a).eq_or_lt with ha | ha
  · simp [← ha]
  by_cases hp : P a
  · simp [hp, h a (mem_supp.mpr ha) hp]
  · simp only [ite_eq_right hp]
    split <;> simp [p.nonneg]

theorem vol_le (p : Law A) (P : A → Prop) : p.vol P ≤ 1 := by
  have h := p.vol_mono (P := P) (Q := fun _ => True) (by simp)
  simpa [vol, sum_mass] using h

theorem vol_full (p : Law A) {P : A → Prop} (h : ∀ a ∈ p.supp, P a) : p.vol P = 1 := by
  have he := p.vol_mono (P := fun _ => True) (Q := P) (fun a ha _ => h a ha)
  exact le_antisymm (p.vol_le _) (by simpa [vol, sum_mass] using he)

def Upper (p : Law A) (r : A → ℕ) (P : A → Prop) : Prop :=
  ∀ a ∈ p.supp, ∀ b ∈ p.supp, r a ≤ r b → P a → P b

/-- One list of n choices rounds *all* upper events in the same direction. -/
structure Quantile (p : Law A) (r : A → ℕ) {n : ℕ} (q : Fin n → A) : Prop where
  mem : ∀ j, q j ∈ p.supp
  desc : Antitone (r ∘ q)
  upper : ∀ P, p.Upper r P → ∀ j, P (q j) ↔ ((j.val + 1 : ℕ) : ℝ) ≤ n * p.vol P

theorem quantile (p : Law A) (r : A → ℕ) (n : ℕ) : ∃ q : Fin n → A, p.Quantile r q := by
  let tail := fun a => p.vol (fun b => r a ≤ r b)
  let eligible := fun j : Fin n =>
    p.supp.filter (fun a => ((j.val + 1 : ℕ) : ℝ) ≤ n * tail a)
  obtain ⟨a₀,h₀,hmin⟩ := exists_min_image p.supp r p.supp_nonempty
  have he (j : Fin n) : (eligible j).Nonempty := by
    refine ⟨a₀, mem_filter.mpr ⟨h₀, ?_⟩⟩
    have hv : tail a₀ = 1 := p.vol_full hmin
    rw [hv, mul_one]
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  choose q hq hm using fun j => exists_max_image (eligible j) r (he j)
  have hmem (j : Fin n) : q j ∈ p.supp := (mem_filter.mp (hq j)).1
  have ht (j : Fin n) : ((j.val + 1 : ℕ) : ℝ) ≤ n * tail (q j) := (mem_filter.mp (hq j)).2
  refine ⟨q,hmem,?_,?_⟩
  · intro i j hij
    refine hm i (q j) (mem_filter.mpr ⟨hmem _, le_trans ?_ (ht j)⟩)
    exact_mod_cast Nat.add_le_add_right (show i.val ≤ j.val from hij) 1
  · intro P hP j
    constructor
    · intro h
      exact (ht j).trans (mul_le_mul_of_nonneg_left
        (p.vol_mono (fun b hb hr => hP _ (hmem j) b hb hr h)) (Nat.cast_nonneg _))
    · intro h
      have hex : (p.supp.filter P).Nonempty := by
        by_contra hno
        have hv : p.vol P ≤ p.vol (fun _ => False) :=
          p.vol_mono (fun a ha hap => hno ⟨a,mem_filter.mpr ⟨ha,hap⟩⟩)
        have hn : n * p.vol P ≤ 0 := by
          simpa [vol] using mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n : (0:ℝ) ≤ n)
        exact (show (0:ℝ) < ((j.val + 1 : ℕ) : ℝ) by positivity).not_ge (h.trans hn)
      obtain ⟨a,ha,hlo⟩ := exists_min_image _ r hex
      obtain ⟨ha',hpa⟩ := mem_filter.mp ha
      have hvol : p.vol P ≤ tail a := p.vol_mono (fun b hb hpb =>
        hlo b (mem_filter.mpr ⟨hb,hpb⟩))
      have ha'' : a ∈ eligible j := mem_filter.mpr
        ⟨ha', h.trans (mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg _))⟩
      exact hP a ha' _ (hmem _) (hm j a ha'') hpa

variable {p : Law A} {r : A → ℕ} {n : ℕ} {q : Fin n → A}

theorem Quantile.count (h : p.Quantile r q) (P : A → Prop) (hP : p.Upper r P) :
    (univ.filter fun j => P (q j)).card = ⌊(n : ℝ) * p.vol P⌋₊ := by
  let m := ⌊(n : ℝ) * p.vol P⌋₊
  have hm : m ≤ n := (Nat.floor_mono
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (p.vol_le P))).trans_eq (Nat.floor_natCast n)
  have he (j : Fin n) : P (q j) ↔ j.val < m :=
    (h.upper P hP j).trans ((Nat.le_floor_iff
      (mul_nonneg (Nat.cast_nonneg n) (p.vol_nonneg P))).symm.trans Nat.lt_iff_add_one_le.symm)
  rcases hm.eq_or_lt with hm | hm
  · have hv : (univ.filter fun j => P (q j)) = univ :=
      filter_true_of_mem (fun j _ => (he j).mpr (by rw [hm]; exact j.isLt))
    rw [hv,card_fin]
    exact hm.symm
  · have hv : (univ.filter fun j => P (q j)) = Iio (⟨m,hm⟩ : Fin n) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
      exact he j
    rw [hv,Fin.card_Iio]

end Law

end MathLab.FiniteInfo

