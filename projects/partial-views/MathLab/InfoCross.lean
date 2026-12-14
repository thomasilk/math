module

public import MathLab.InfoBase

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

private theorem strict_tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (hn : x ≠ y) :
    Real.negMulLog x < y - x - x * Real.log y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using lt_of_le_of_ne hy hn
  have k := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos (hs h) h)
      (by rw [Ne, div_eq_iff h.ne', one_mul]; exact Ne.symm hn)) h
  rw [Real.log_div (hs h).ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at k
  rw [Real.negMulLog_eq_neg]
  linarith

theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x → 0 < y) :
    Real.negMulLog x ≤ y - x - x * Real.log y := by
  by_cases e : x = y
  · simp [e, Real.negMulLog_eq_neg]
  · exact (strict_tangent x y hx hy hs e).le

def cross (p q : Law A) : ℝ := -∑ x, p x * Real.log (q x)

@[simp] theorem cross_self (p : Law A) : p.cross p = p.H := p.H_eq.symm

theorem cross_formula (p q : Law A) :
    p.cross q = ∑ x, (q x - p x - p x * Real.log (q x)) := by
  simp only [cross, sum_sub_distrib, sum_mass, sub_self, zero_sub]

/-- Gibbs' inequality, including zero entries. -/
theorem H_le_cross (p q : Law A) (hs : ∀ x, 0 < p x → 0 < q x) : p.H ≤ p.cross q := by
  rw [cross_formula, H]
  exact sum_le_sum fun x _ => tangent _ _ (p.nonneg x) (q.nonneg x) (hs x)

theorem eq_of_H_eq_cross (p q : Law A) (hs : ∀ x, 0 < p x → 0 < q x)
    (h : p.H = p.cross q) : p = q := by
  rw [cross_formula, H] at h
  have he := (sum_eq_sum_iff_of_le
    (s := univ) (fun x _ => tangent _ _ (p.nonneg x) (q.nonneg x) (hs x))).mp h
  ext x
  by_contra hne
  exact (strict_tangent _ _ (p.nonneg x) (q.nonneg x) (hs x) hne).ne (he x (mem_univ x))

end Law

end MathLab.FiniteInfo

