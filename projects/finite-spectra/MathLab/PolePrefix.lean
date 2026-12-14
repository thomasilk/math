import MathLab.DelayClassify
import MathLab.PoleMatch

/-! Put k unweighted links in front of the factorial shift. A finite prefix has no cost in the limiting rate. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay

def lengthWeight (d k i : ℕ) := heights (d+1) 1 (i-k)
def stepWeight (d k i : ℕ) : ℂ := ↑(lengthWeight d k i / lengthWeight d k (i+1))

theorem length_pos (d k i : ℕ) : 0 < lengthWeight d k i := heights_pos _ _ _

theorem length_bound (d k i j : ℕ) :
    lengthWeight d k i * lengthWeight d k j ≤ lengthWeight d k (i+j) := by
  apply (heights_add (d+1) 1 (i-k) (j-k)).trans
  unfold lengthWeight heights
  simp only [pow_one]
  exact_mod_cast Nat.factorial_le (Nat.div_le_div_right (by omega : i-k+(j-k) ≤ i+j-k))

theorem step_bound (d k i : ℕ) : ‖stepWeight d k i‖ ≤ 1 := by
  have hp := length_pos d k (i+1)
  have hi := length_pos d k i
  have hu : 1 ≤ lengthWeight d k 1 := by
    unfold lengthWeight heights
    rw [pow_one];exact_mod_cast Nat.factorial_pos _
  rw [stepWeight,norm_real,Real.norm_of_nonneg (by positivity),div_le_one hp]
  exact (le_mul_of_one_le_right hi.le hu).trans (length_bound d k i 1)

theorem step_ne (d k i : ℕ) : stepWeight d k i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero (length_pos _ _ _).ne' (length_pos _ _ _).ne')

def prefixMove (d k : ℕ) (x : Seqs) : Seqs where
  toFun i := stepWeight d k i * x (i+1)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have hu := zero_at_infty x
    rw [cocompact_eq_atTop] at hu ⊢
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (hu.comp (tendsto_add_atTop_nat 1)))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (step_bound d k i)

def prefixShift (d k : ℕ) : Seqs →L[ℂ] Seqs := by
  let L : Seqs →ₗ[ℂ] Seqs :=
    { toFun := prefixMove d k
      map_add' := fun x y => ZeroAtInftyContinuousMap.ext (fun i => mul_add _ _ _)
      map_smul' := fun a x => ZeroAtInftyContinuousMap.ext
        (fun i => mul_left_comm (stepWeight d k i) a (x (i+1))) }
  refine L.mkContinuous 1 (fun x => sup_bound (by positivity) ?_)
  intro n
  change ‖stepWeight d k n * x (n+1)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (step_bound d k n) (pointwise x _) (norm_nonneg _) zero_le_one

theorem prefix_apply (d k : ℕ) (x : Seqs) (i : ℕ) :
    prefixShift d k x i = stepWeight d k i * x (i+1) := rfl

theorem prefix_power (d k n : ℕ) (x : Seqs) (i : ℕ) :
    (prefixShift d k^n) x i = ↑(lengthWeight d k i / lengthWeight d k (i+n)) * x (i+n) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,one_apply_eq_self,add_zero,div_self (length_pos d k i).ne',ofReal_one,one_mul]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,prefix_apply,ih,stepWeight,show i+1+n = i+(n+1) by omega,
      ← mul_assoc,← ofReal_mul,div_mul_div_cancel₀ (length_pos d k (i+1)).ne']

theorem prefix_norm (d k n : ℕ) : ‖prefixShift d k^n‖ ≤ (lengthWeight d k n)⁻¹ := by
  have hk := length_pos d k n
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply sup_bound (by positivity)
  intro i
  have hi := length_pos d k i
  have hn := length_pos d k (i+n)
  rw [prefix_power,norm_mul,norm_real,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul _ (pointwise x _) (norm_nonneg _) (by positivity)
  rw [← one_div,div_le_div_iff₀ hn hk,one_mul]
  exact length_bound d k i n

end MathLab.Pole
