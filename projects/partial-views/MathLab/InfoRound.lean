module

public import MathLab.InfoMinimax

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

/-- Number of whole coordinates assigned to each option. -/
def copies (p : Law A) (n : ℕ) (a : A) : ℕ := ⌊(n : ℝ) * p a⌋₊

theorem copies_le (p : Law A) (n : ℕ) (a : A) : (p.copies n a : ℝ) ≤ n * p a :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (p.nonneg a))

theorem total_copies (p : Law A) (n : ℕ) : ∑ a, p.copies n a ≤ n := by
  have h := sum_le_sum (s := univ) fun a _ => p.copies_le n a
  rw [← mul_sum, sum_mass, mul_one, ← Nat.cast_sum] at h
  exact_mod_cast h

theorem copies_cost (p : Law A) (n : ℕ) (cost : A → ℝ) (h : ∀ a, 0 ≤ cost a) :
    ∑ a, (p.copies n a : ℝ) * cost a ≤ n * p.avg cost := by
  rw [avg, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p.copies_le n a) (h a)

theorem copies_rate (p : Law A) (n : ℕ) (r : A → ℝ) (h : ∀ a, 0 ≤ r a) :
    n * p.avg r - ∑ a, r a ≤ ∑ a, (p.copies n a : ℝ) * r a := by
  rw [sub_le_iff_le_add, avg, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_assoc, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (h a)

/-- Free positions receive a zero-cost fallback letter. No divisibility assumptions. -/
theorem allocate (p : Law A) (n : ℕ) (a₀ : A) :
    ∃ f : Fin n → A, ∀ g : A → ℝ, g a₀ = 0 →
      ∑ j, g (f j) = ∑ a, (p.copies n a : ℝ) * g a := by
  let count : Option A → ℕ
    | none => n - ∑ a, p.copies n a
    | some a => p.copies n a
  let slot : Option A → A
    | none => a₀
    | some a => a
  have he : Fintype.card (Σ i, Fin (count i)) = n := by
    rw [Fintype.card_sigma, Fintype.sum_option]
    simp only [Fintype.card_fin, count, Nat.sub_add_cancel (p.total_copies n)]
  let e := Fintype.equivFinOfCardEq he
  refine ⟨fun j => slot (e.symm j).1, fun g hg => ?_⟩
  rw [Fintype.sum_equiv e.symm _ (fun z => g (slot z.1)) (fun _ => rfl),
    Fintype.sum_sigma, Fintype.sum_option]
  simp [slot, count, hg]

end Law

end MathLab.FiniteInfo

