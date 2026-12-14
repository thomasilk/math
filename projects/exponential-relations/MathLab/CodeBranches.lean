module

public import MathLab.CodeDensity

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {s t : ℝ} {a b : ℕ → Bool}

/-- For each fresh bit, choose one of two adjacent digits. -/
def topDigit (t : ℝ) : ℕ := ⌊Real.exp t - 2 - seed - 1/2⌋₊

def branch (t : ℝ) (u : Bool) : ℕ := if u then topDigit t else topDigit t - 1

def nextTail (t : ℝ) (u : Bool) : ℝ := Real.exp t - 2 - branch t u

theorem top_pos (h : seed+1/2 ≤ t) : 1 ≤ topDigit t := by
  rw [topDigit,Nat.le_floor_iff' (by decide : 1 ≠ 0)]
  have hh := Real.exp_le_exp.mpr h
  rw [Real.exp_add,seed_spec.2] at hh
  norm_num
  nlinarith [seed_bounds.1,Real.add_one_le_exp (1/2)]

theorem distinct (h : seed+1/2 ≤ t) : Injective (branch t) := by
  have hh := top_pos h
  rintro (_|_) (_|_) e <;> simp only [branch,ite_true,Bool.false_eq_true,ite_false] at e ⊢ <;>
    first | rfl | omega

theorem branch_range (h : seed+1/2 ≤ t) (u : Bool) :
    seed+1/2 ≤ nextTail t u ∧ nextTail t u < seed+5/2 := by
  have hh := top_pos h
  have ha : 0 ≤ Real.exp t - 2 - seed - 1/2 := by
    have hh' := Real.exp_le_exp.mpr h
    rw [Real.exp_add,seed_spec.2] at hh'
    nlinarith [seed_bounds.1,Real.add_one_le_exp (1/2)]
  have he : (branch t u : ℝ) ≤ topDigit t ∧ (topDigit t : ℝ) ≤ branch t u + (1:ℝ) := by
    norm_cast
    cases u <;> simp [branch]
    omega
  have hn : Real.exp t - 2 - seed - 1/2 < topDigit t + (1:ℝ) := Nat.lt_floor_add_one _
  have hu : (topDigit t : ℝ) ≤ Real.exp t - 2 - seed - 1/2 := Nat.floor_le ha
  unfold nextTail
  constructor <;> linarith

def walk (t : ℝ) (a : ℕ → Bool) : ℕ → ℝ
  | 0 => t
  | n+1 => nextTail (walk t a n) (a n)

def spell (t : ℝ) (a : ℕ → Bool) (n : ℕ) : ℕ := branch (walk t a n) (a n)

theorem walk_lower (ht : seed+1/2 ≤ t) (a : ℕ → Bool) (n : ℕ) :
    seed+1/2 ≤ walk t a n := by
  induction n with
  | zero => exact ht
  | succ n ih => exact (branch_range ih _).1

theorem spell_names (ht : seed+1/2 ≤ t) (a : ℕ → Bool) : Names (spell t a) t := by
  refine ⟨walk t a,⟨⟨max t (seed+5/2),?_⟩,?_⟩,rfl⟩
  · rintro (_|n)
    · exact le_max_left _ _
    exact (branch_range (walk_lower ht a n) _).2.le.trans (le_max_right _ _)
  · intro n
    have hh : 0 ≤ walk t a (n+1) := by linarith [walk_lower ht a (n+1),seed_spec.1]
    have he : walk t a (n+1) + (spell t a n + 2 : ℝ) = Real.exp (walk t a n) := by
      rw [walk,nextTail,spell]
      ring
    rw [letter,max_eq_left hh,he,Real.log_exp]

theorem spell_injective (ht : seed+1/2 ≤ t) : Injective (spell t) := by
  intro u v h
  have hw (n : ℕ) : walk t u n = walk t v n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change Real.exp (walk t u n) - 2 - spell t u n =
        Real.exp (walk t v n) - 2 - spell t v n
      rw [ih,h]
  funext n
  apply distinct (walk_lower ht v n)
  have hh := congrFun h n
  unfold spell at hh
  rwa [hw n] at hh

end MathLab.LogCode

