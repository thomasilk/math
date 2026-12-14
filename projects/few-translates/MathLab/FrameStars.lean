import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The sharpness example has coordinates labelled by k-subsets of an
m-element set. A star consists of the coordinates containing one fixed
label. The following estimates count coordinates surviving t stars.
-/
noncomputable section
namespace MathLab.Fill
open Real

theorem star_step {u w k : ℕ} (hk : k < u) (hw : u ≤ w) :
    ((w+1).choose k : ℝ) ≤ exp (k / ((u:ℝ) - k)) * (w.choose k : ℝ) := by
  have hp : (k : ℝ) < u := by exact_mod_cast hk
  have hq : (u : ℝ) ≤ w := by exact_mod_cast hw
  have hr : 0 < (w:ℝ)+1-k := by linarith
  have he : (w.choose k : ℝ) * ((w:ℝ)+1) =
      ((w+1).choose k : ℝ) * ((w:ℝ)+1-k) := by
    have hc := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq w k)
    simpa only [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ w+1), Nat.cast_add, Nat.cast_one] using hc
  have he' : ((w+1).choose k : ℝ) = ((k:ℝ)/((w:ℝ)+1-k) + 1) * (w.choose k : ℝ) := by
    field_simp
    linarith only [he]
  rw [he']
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (add_one_le_exp _)
  exact add_le_add_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (sub_pos.mpr hp) (by linarith)) _

theorem star_growth {u k : ℕ} (hk : k < u) (t : ℕ) :
    ((u+t).choose k : ℝ) ≤ exp (t * ((k:ℝ) / (u-k:ℝ))) * (u.choose k : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ (_ / _),
      exp_add, mul_assoc]
    exact (star_step hk (Nat.le_add_right ..)).trans
      (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

theorem star_ratio {m k t : ℕ} (h : k+t < m) :
    exp (-(t * ((k:ℝ) / ((m:ℝ)-t-k)))) ≤
      ((m-t).choose k : ℝ) / (m.choose k : ℝ) := by
  have ht : t ≤ m := by omega
  have hk : k < m-t := by omega
  have hm : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
  have hd := star_growth hk t
  rw [Nat.sub_add_cancel ht, Nat.cast_sub ht] at hd
  rwa [le_div_iff₀ hm, exp_neg, inv_mul_le_iff₀ (exp_pos _)]

end MathLab.Fill

