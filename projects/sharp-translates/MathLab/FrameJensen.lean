import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
For eigenvalues λ in [0,1] sample indices proportionally to λ and
apply Jensen to each power of (1-λ). Summing those inequalities gives
a sharp lower bound depending on only two moments of λ.
-/
noncomputable section
namespace MathLab.Fill
open Finset
variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {a b : ℝ}

theorem size_biased (h₀ : ∀ i, 0 ≤ x i) (h₁ : ∀ i, x i ≤ 1) (ha : 0 < a)
    (hs : ∑ i, x i = a) (hq : ∑ i, (x i)^2 = b) (t : ℕ) :
    a * (1 - b / a) ^ t ≤ ∑ i, x i * (1 - x i) ^ t := by
  let w i := x i / a
  have hw (i) (_ : i ∈ (univ : Finset ι)) : 0 ≤ w i := div_nonneg (h₀ i) ha.le
  have hw' : ∑ i, w i = 1 := by rw [show (∑ i, w i) = (∑ i, x i) / a from
    (Finset.sum_div ..).symm, hs, div_self ha.ne']
  have hm : ∑ i, w i * (1 - x i) = 1 - b / a := by
    calc
      _ = ∑ i, (w i - x i ^ 2 / a) := by
        apply sum_congr rfl
        intro i _
        unfold w
        ring
      _ = _ := by rw [sum_sub_distrib, hw', ← Finset.sum_div, hq]
  have hj := (convexOn_pow (𝕜 := ℝ) t).map_sum_le hw hw' (p := fun i => 1 - x i)
    (fun i _ => sub_nonneg.mpr (h₁ i))
  simp only [smul_eq_mul, hm] at hj
  refine le_trans (mul_le_mul_of_nonneg_left hj ha.le) ?_
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold w
    field_simp)

theorem moment_lower (h₀ : ∀ i, 0 ≤ x i) (h₁ : ∀ i, x i ≤ 1)
    (ha : 0 < a) (hb : 0 < b)
    (hs : ∑ i, x i = a) (hq : ∑ i, (x i)^2 = b) (t : ℕ) :
    a^2 / b * (1 - (1 - b / a) ^ t) ≤
      (Fintype.card ι : ℝ) - ∑ i, (1 - x i) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := size_biased h₀ h₁ ha hs hq t
    have hL : a^2 / b * (1 - (1 - b / a) ^ (t+1)) =
        a^2 / b * (1 - (1 - b / a)^t) + a * (1 - b / a)^t := by
      rw [pow_succ _ t]
      generalize (1 - b / a)^t = z
      field_simp
      ring
    have hR : ∑ i, (1 - x i) ^ (t+1) =
        (∑ i, (1 - x i)^t) - ∑ i, x i * (1 - x i)^t := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [hL, hR]
    linarith only [ih,h]

end MathLab.Fill
