module

public import MathLab.CodeBounded
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {s t : ℝ}

theorem seed_bounds : 1 < seed ∧ seed < 4/3 := by
  have hh {x y : ℝ} (hy : 0 < y)
      (h : Real.exp x - x < Real.exp y - y) : x < y := by
    rcases lt_trichotomy x y with h'|h'|h'
    · exact h'
    · rw [h'] at h
      exact False.elim (lt_irrefl _ h)
    · exact False.elim ((exp_sub_lt hy h').not_ge h.le)
  constructor
  · apply hh seed_spec.1
    linarith [Real.exp_one_lt_d9,seed_spec.2]
  · apply hh (by norm_num)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/3)) (Real.exp_pos 1).le
    rw [← Real.exp_add,show (1:ℝ)+1/3=4/3 by norm_num] at h
    linarith [Real.exp_one_gt_d9,seed_spec.2]

/-- Largest digit leaving a tail at least as large as the least word. -/
def take (t : ℝ) : ℕ := ⌊Real.exp t - 2 - seed⌋₊

def rest (t : ℝ) : ℝ := Real.exp t - 2 - take t

def greedy (t : ℝ) (n : ℕ) : ℕ := take (rest^[n] t)

theorem step (ht : seed ≤ t) : seed ≤ rest t ∧ rest t < seed + 1 := by
  have hp : 0 ≤ Real.exp t - 2 - seed := by
    linarith [Real.exp_le_exp.mpr ht,seed_spec.2]
  unfold rest take
  constructor <;> linarith [Nat.floor_le hp,Nat.lt_floor_add_one (Real.exp t - 2 - seed)]

theorem in_range (ht : seed ≤ t) (n : ℕ) : seed ≤ rest^[n] t := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (step ih).1

theorem greedy_bound (ht : seed ≤ t) (n : ℕ) : greedy t (n+1) ≤ 5 := by
  have hh := step (in_range ht n)
  have he := Real.exp_lt_exp.mpr hh.2
  rw [Real.exp_add,seed_spec.2] at he
  have hu : (seed + 2)*Real.exp 1 < seed + 2 + 6 := by
    nlinarith [seed_bounds.1,seed_bounds.2,Real.exp_one_lt_d9]
  rw [greedy,iterate_succ_apply',take]
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt' (by decide : 6 ≠ 0)]
  norm_num
  linarith

theorem parse (ht : seed ≤ t) : letter (take t) (rest t) = t := by
  rw [letter,max_eq_left (seed_spec.1.le.trans (step ht).1),rest,
    show Real.exp t - 2 - take t + (take t + 2 : ℝ) = Real.exp t by ring,Real.log_exp]

theorem greedy_names (ht : seed ≤ t) : Names (greedy t) t := by
  refine ⟨fun n => rest^[n] t,⟨⟨max t (seed+1),?_⟩,?_⟩,rfl⟩
  · rintro (_|n)
    · exact le_max_left _ _
    · rw [iterate_succ_apply']
      exact (step (in_range ht n)).2.le.trans (le_max_right _ _)
  · intro n
    rw [iterate_succ_apply']
    exact (parse (in_range ht n)).symm

theorem greedy_aperiodic (hd : Discrepancy) (ht : seed ≤ t) (he : (t : ℂ) ∈ Liouvillian) :
    ¬ Repeats (greedy t) := never_repeats hd (greedy_names ht) he

end MathLab.LogCode

