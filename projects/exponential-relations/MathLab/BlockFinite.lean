module

public import MathLab.BlockReal

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Series

/-- Subtract the constant term from each exponential. -/
def term (x : ℝ) (j : ℕ) := Real.exp (x^(j+1)) - 1

def level (m : ℕ) (r x : ℝ) := (∑ j ∈ Finset.range m, term x j) - r*x

variable {r x y : ℝ}

theorem term_mono (j : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) : term x j ≤ term y j :=
  sub_le_sub (Real.exp_le_exp.mpr (pow_le_pow_left₀ hx hxy _)) le_rfl

theorem term_pos (j : ℕ) (hx : 0 < x) : 0 < term x j := by
  apply sub_pos.mpr
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (pow_pos hx (j+1))

theorem term_zero : term x 0 = Real.exp x - 1 := by simp [term]

theorem level_lt {m : ℕ} (hm : 0 < m) (hr : r ≤ 1) (hx : 0 ≤ x) (hxy : x < y) :
    level m r x < level m r y := by
  have hu : r * (y-x) < term y 0 - term x 0 := by
    rw [term_zero,term_zero,sub_sub_sub_cancel_right]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hxy.le) hr).trans_lt (Row.rise hx hxy)
  have h1 : r * (y-x) < (∑ j ∈ Finset.range m, term y j) - ∑ j ∈ Finset.range m, term x j := by
    rw [← Finset.sum_sub_distrib]
    exact hu.trans_le (Finset.single_le_sum (f := fun i => term y i - term x i)
      (fun j _ => sub_nonneg.mpr (term_mono j hx hxy.le)) (Finset.mem_range.mpr hm))
  unfold level
  linarith

theorem solve {m : ℕ} (hm : 2 ≤ m) (hr : r ≤ 1) :
    ∃! x : ℝ, 0 < x ∧ level m r x = 1 := by
  have ht : Continuous (level m r) := by unfold level term; fun_prop
  have hl : level m r 0 < 1 := by simp [level,term]
  have hu : 1 < level m r 1 := by
    have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
    simp only [level,term,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    nlinarith [Real.exp_one_gt_d9]
  obtain ⟨z,hz,he⟩ := intermediate_value_Ioo zero_le_one ht.continuousOn
    (show (1 : ℝ) ∈ Set.Ioo (level m r 0) (level m r 1) from ⟨hl,hu⟩)
  refine ⟨z,⟨hz.1,he⟩,fun y ⟨hy,h⟩ => ?_⟩
  rcases lt_trichotomy y z with g|g|g
  · exact ((level_lt (by omega : 0 < m) hr hy.le g).ne (h.trans he.symm)).elim
  · exact g
  · exact ((level_lt (by omega : 0 < m) hr hz.1.le g).ne (he.trans h.symm)).elim

def root (hr : r ≤ 1) (n : ℕ) := (solve (Nat.le_add_left 2 n) hr).exists.choose

variable (hr : r ≤ 1)
theorem spec (n : ℕ) : 0 < root hr n ∧ level (n+2) r (root hr n) = 1 :=
  (solve (Nat.le_add_left 2 n) hr).exists.choose_spec

theorem equation (n : ℕ) :
    ∑ j ∈ Finset.range (n+2), term (root hr n) j = 1 + r * root hr n :=
  sub_eq_iff_eq_add.mp (spec hr n).2

theorem below (n : ℕ) : root hr n < 1 := by
  have hh : (2:ℝ) ≤ ↑(n+2) := by exact_mod_cast Nat.le_add_left 2 n
  have hu : 1 < level (n+2) r 1 := by
    simp only [level,term,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    nlinarith [Real.exp_one_gt_d9]
  by_contra! h
  rcases h.eq_or_lt with h|h
  · exact hu.ne ((spec hr n).2.symm.trans (congrArg (level _ r) h.symm))
  · exact (hu.trans (level_lt (by omega) hr zero_le_one h)).ne (spec hr n).2.symm

theorem decreasing : StrictAnti (root hr) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hu : 1 < level (n.succ+2) r (root hr n) := by
    rw [show n.succ+2=n+2+1 by omega,level,Finset.sum_range_succ,equation]
    linarith [term_pos (n+2) (spec hr n).1]
  by_contra! h
  rcases h.eq_or_lt with h|h
  · exact hu.ne ((spec hr n.succ).2.symm.trans (congrArg (level _ r) h.symm))
  · exact (hu.trans (level_lt (by omega) hr (spec hr n).1.le h)).ne (spec hr n.succ).2.symm

end Series

end MathLab.Blocks

