module

public import MathLab.InfoUniform

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

variable (w : A → ℝ)

/-- The probability law proportional to nonnegative weights of positive total. -/
def normalize (hw : ∀ a, 0 ≤ w a) (ht : 0 < ∑ a, w a) : Law A where
  mass a := w a / ∑ x, w x
  nonneg a := div_nonneg (hw a) ht.le
  total := by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ ht.ne'

theorem pos_norm (hw : ∀ a, 0 ≤ w a) (ht : 0 < ∑ a, w a) (a : A) :
    0 < normalize w hw ht a ↔ 0 < w a := div_pos_iff_of_pos_right ht

theorem pos_total (p : Law A) (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ a, 0 < p a → 0 < w a) : 0 < ∑ a, w a := by
  obtain ⟨a,ha⟩ := p.some_pos
  exact (hs a ha).trans_le (single_le_sum (fun x _ => hw x) (mem_univ _))

theorem average_log (p : Law A) (hw : ∀ a, 0 ≤ w a) (ht : 0 < ∑ a, w a)
    (hs : ∀ a, 0 < p a → 0 < w a) :
    p.cross (normalize w hw ht) + ∑ a, p a * Real.log (w a) = Real.log (∑ a, w a) := by
  rw [cross, neg_add_eq_sub, ← sum_sub_distrib]
  simp only [← mul_sub]
  apply p.weighted_const
  intro a ha
  simp only [normalize, Real.log_div (hs a ha).ne' ht.ne']
  ring

theorem gibbs_upper (p : Law A) (hw : ∀ a, 0 ≤ w a) (hs : ∀ a, 0 < p a → 0 < w a) :
    p.H + ∑ a, p a * Real.log (w a) ≤ Real.log (∑ a, w a) := by
  have ht := p.pos_total w hw hs
  rw [← p.average_log w hw ht hs]
  exact add_le_add (p.H_le_cross _ fun a ha => (pos_norm w hw ht _).mpr (hs a ha)) le_rfl

theorem gibbs_eq (hw : ∀ a, 0 ≤ w a) (ht : 0 < ∑ a, w a) :
    (normalize w hw ht).H + ∑ a, normalize w hw ht a * Real.log (w a) =
      Real.log (∑ a, w a) := by
  rw [← cross_self]
  exact average_log _ _ hw ht (fun a => (pos_norm w hw ht a).mp)

end Law

end MathLab.FiniteInfo

