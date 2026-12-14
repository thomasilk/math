import MathLab.PolePrefix

/-! Pad the measurement by k coordinates. At times k+n the shifted measurement is a diagonal image of the old orbit. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay

def pad (d k : ℕ) : Seqs where
  toFun i := if i < k then (if i + 1 = k then -1 else 0) else feed d (i-k)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have hu := zero_at_infty (feed d)
    rw [cocompact_eq_atTop] at hu ⊢
    apply (hu.comp (tendsto_sub_atTop_nat k)).congr'
    filter_upwards [eventually_ge_atTop k] with i hi
    simp [hi.not_gt]

theorem pad_apply (d k i : ℕ) : pad d k i =
    if i < k then (if i+1 = k then -1 else 0) else feed d (i-k) := rfl

def ratioAt (d k i : ℕ) : ℂ := ↑(lengthWeight d k i / heights (d+1) 1 i)

theorem ratioAt_ne (d k i : ℕ) : ratioAt d k i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero (length_pos _ _ _).ne' (heights_pos _ _ _).ne')

theorem ratioAt_bound (d k i : ℕ) : ‖ratioAt d k i‖ ≤ 1 := by
  have hp := heights_pos (d+1) 1 i
  have hy := length_pos d k i
  rw [ratioAt,norm_real,Real.norm_of_nonneg (by positivity),div_le_one hp]
  unfold lengthWeight heights
  simp only [pow_one]
  exact_mod_cast Nat.factorial_le (Nat.div_le_div_right (Nat.sub_le i k))

def diagonalOn (d k : ℕ) (x : Seqs) : Seqs where
  toFun i := ratioAt d k i * x i
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty x))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ratioAt_bound d k i)

def adjust (d k : ℕ) : Seqs →L[ℂ] Seqs := by
  let L : Seqs →ₗ[ℂ] Seqs :=
    { toFun := diagonalOn d k
      map_add' := fun x y => ZeroAtInftyContinuousMap.ext (fun i => mul_add _ _ _)
      map_smul' := fun a x => ZeroAtInftyContinuousMap.ext
        (fun i => mul_left_comm (ratioAt d k i) a (x i)) }
  refine L.mkContinuous 1 (fun x => sup_bound (by positivity) ?_)
  intro n
  change ‖ratioAt d k n * x n‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (ratioAt_bound d k n) (pointwise x _) (norm_nonneg _) zero_le_one

theorem adjust_apply (d k : ℕ) (x : Seqs) (i : ℕ) :
    adjust d k x i = ratioAt d k i * x i := rfl

theorem adjust_spike (d k i : ℕ) : adjust d k (spike i) = ratioAt d k i • spike i := by
  apply ZeroAtInftyContinuousMap.ext
  intro j
  rw [adjust_apply,ZeroAtInftyContinuousMap.smul_apply,smul_eq_mul,spike_apply]
  by_cases h : j = i <;> simp [h]

theorem padded_tail (d k n : ℕ) : (prefixShift d k^(k+n)) (pad d k) =
    adjust d k ((device d^n) (feed d)) := by
  apply ZeroAtInftyContinuousMap.ext
  intro i
  have hi : ¬ i+(k+n) < k := by omega
  rw [prefix_power,pad_apply,ite_eq_right hi,adjust_apply,device,shift_power,ratioAt,← mul_assoc,
    ← ofReal_mul,div_mul_div_cancel₀ (heights_pos _ _ _).ne',lengthWeight,lengthWeight,
    show i+(k+n)-k = i+n by omega]

end MathLab.Pole
