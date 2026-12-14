module

public import MathLab.FieldRealTree
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open scoped NNReal
open Function
variable {ι : Type}

/-- Digit k represents a shift by k+2. Clipping a negative input is useful
during iteration and has no effect at a fixed point. -/
def letter (k : ℕ) (x : ℝ) : ℝ := Real.log (max x 0 + (k+2 : ℝ))

theorem letter_pos (k : ℕ) (x : ℝ) : 0 < letter k x := by
  apply Real.log_pos
  linarith [le_max_right x (0 : ℝ),Nat.cast_nonneg (α := ℝ) k]

theorem letter_le (k : ℕ) (x y : ℝ) : letter k x - letter k y ≤ |x-y|/2 := by
  let a := max x 0 + (k+2 : ℝ)
  let b := max y 0 + (k+2 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 2 ≤ b := by
    unfold b
    linarith [le_max_right y (0 : ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hb' : 0 < b := by linarith
  have he : max x 0 ≤ |x-y| + max y 0 := by
    apply max_le
    · linarith [le_abs_self (x-y),le_max_left y (0 : ℝ)]
    · exact add_nonneg (abs_nonneg _) (le_max_right _ _)
  change Real.log a - Real.log b ≤ _
  rw [← Real.log_div ha.ne' hb'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb')).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hb']
  have hu : a ≤ |x-y|+b := by unfold a b; linarith
  nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (x-y))]

theorem letter_dist (k : ℕ) (x y : ℝ) :
    dist (letter k x) (letter k y) ≤ (1/2) * dist x y := by
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have h := letter_le k y x
  rw [abs_sub_comm y x] at h
  constructor <;> linarith [letter_le k x y]

def systemMap (p : ι → ι) (a : ι → ℕ) (x : ι → ℝ) (i : ι) : ℝ :=
  letter (a i) (x (p i))

theorem contraction [Fintype ι] (p : ι → ι) (a : ι → ℕ) :
    ContractingWith (1/2 : ℝ≥0) (systemMap p a) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  simp only [systemMap,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact (letter_dist _ _ _).trans (mul_le_mul_of_nonneg_left
    (dist_le_pi_dist x y (p i)) (by norm_num))

theorem unique_finite [Finite ι] (p : ι → ι) (a : ι → ℕ) :
    ∃! x : ι → ℝ, IsFixedPt (systemMap p a) x := by
  let _ := Fintype.ofFinite ι
  have h := contraction p a
  exact ⟨_,h.fixedPoint_isFixedPt,fun _ => h.fixedPoint_unique⟩

end MathLab.LogCode

