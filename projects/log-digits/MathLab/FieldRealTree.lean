module

public import MathLab.FieldTree
public import MathLab.CycleExample

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


local notation "F" => Liouvillian

theorem exp_sub_lt {x y : ℝ} (hx : 0 < x) (h : x < y) :
    Real.exp x - x < Real.exp y - y := by
  have ha := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr h.ne'))
    (Real.exp_pos x)
  rw [← Real.exp_add,add_sub_cancel] at ha
  have hb := mul_le_mul_of_nonneg_right (Real.one_le_exp hx.le) (sub_nonneg.mpr h.le)
  linarith

/-- The positive root used to launch the tree exists and is unique. -/
theorem seed_exists : ∃! x : ℝ, 0 < x ∧ Real.exp x = x + 2 := by
  let f (x : ℝ) := Real.exp x - (x + 2)
  have hc : Continuous f := by unfold f; fun_prop
  have ha : f 1 < 0 := by unfold f; linarith [Real.exp_one_lt_d9]
  have hb : 0 < f 2 := by unfold f; linarith [seven_lt_exp]
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (f 1) (f 2) from ⟨ha,hb⟩)
  have hh : 0 < x := zero_lt_one.trans hx.1
  have hu : Real.exp x = x + 2 := sub_eq_zero.mp he
  refine ⟨x, ⟨hh,hu⟩,fun y ⟨hy,hv⟩ => ?_⟩
  rcases lt_trichotomy y x with h|h|h
  · linarith [exp_sub_lt hy h]
  · exact h
  · linarith [exp_sub_lt hh h]

def seed : ℝ := seed_exists.exists.choose

theorem seed_spec : 0 < seed ∧ Real.exp seed = seed + 2 := seed_exists.exists.choose_spec

/-- The empty word means the root. A letter n in front of a word means
take the ordinary real logarithm after adding 2n+1. -/
def tree : List ℕ → ℝ
  | [] => seed
  | n :: w => Real.log (tree w + (2 * (n : ℝ) + 1))

theorem tree_positive (w : List ℕ) : 0 < tree w := by
  induction w with
  | nil => exact seed_spec.1
  | cons n w h =>
    rw [tree]
    apply Real.log_pos
    linarith [Nat.cast_nonneg (α := ℝ) n]

def nodes (w : List ℕ) : ℂ := tree w

theorem nodes_empty : exp (nodes []) = nodes [] + 2 := by
  unfold nodes
  rw [tree,← Complex.ofReal_exp,seed_spec.2,ofReal_add,ofReal_ofNat]

def oddShift (i : ℕ) : F := 2 * i + 1

theorem nodes_cons (i : ℕ) (w : List ℕ) :
    exp (nodes (i :: w)) = nodes w + (oddShift i : ℂ) := by
  unfold nodes
  have hp := tree_positive w
  rw [tree,← Complex.ofReal_exp,Real.exp_log (by positivity),ofReal_add,ofReal_add,ofReal_mul,
    ofReal_ofNat,ofReal_natCast,ofReal_one]
  rfl

/-- Every finite list of distinct words gives algebraically independent
positive real numbers, viewed inside the complex numbers. -/
theorem tree_independent (hd : Discrepancy) : AlgebraicIndependent F nodes := by
  apply word_tree hd 2 oddShift _ _ nodes_empty (two_root hd nodes_empty) nodes_cons
  · intro i j h
    unfold oddShift at h
    exact Nat.cast_injective (R := F) (mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
      (add_right_cancel h))
  · intro i h
    have hh : ((2*i+1 : ℕ) : F) = ((2 : ℕ) : F) := by
      push_cast
      exact h
    have := Nat.cast_injective (R := F) hh
    omega

end MathLab.ClosedTuples

