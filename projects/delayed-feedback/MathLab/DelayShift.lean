import MathLab.Exceptional
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! An explicit family of weighted backward shifts on the Banach space of complex sequences tending to zero. Every mth step brings a factorial weight of order p. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

abbrev Seqs := ZeroAtInftyContinuousMap ℕ ℂ

theorem pointwise (x : Seqs) (n : ℕ) : ‖x n‖ ≤ ‖x‖ :=
  x.toBCF.norm_coe_le_norm n

theorem sup_bound {x : Seqs} {C : ℝ} (hc : 0 ≤ C) (h : ∀ n : ℕ, ‖x n‖ ≤ C) :
    ‖x‖ ≤ C := (BoundedContinuousFunction.norm_le (f:=x.toBCF) hc).mpr h

def observe : Seqs →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun x : Seqs => x 0
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Seqs →ₗ[ℂ] ℂ) 1
    (fun x => (pointwise x 0).trans (one_mul ‖x‖).symm.le)

def heights (m p n : ℕ) : ℝ := ((n/m).factorial : ℝ)^p

@[simp] theorem heights_zero (m p : ℕ) : heights m p 0 = 1 := by
  simp [heights]

theorem heights_pos (m p n : ℕ) : 0 < heights m p n := by
  unfold heights
  positivity

theorem heights_add (m p i j : ℕ) :
    heights m p i * heights m p j ≤ heights m p (i+j) := by
  unfold heights
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have ht := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add
    (i/m) (j/m))
  exact_mod_cast ht.trans (Nat.factorial_le Nat.div_add_div_le_add_div)

def weight (m p i : ℕ) : ℂ := ↑(heights m p i / heights m p (i+1))

theorem weight_bound (m p i : ℕ) : ‖weight m p i‖ ≤ 1 := by
  have hp := heights_pos m p (i+1)
  have hi := heights_pos m p i
  have hu : 1 ≤ heights m p 1 := by
    exact one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (1/m))
  rw [weight, norm_real, Real.norm_of_nonneg (by positivity), div_le_one hp]
  exact (le_mul_of_one_le_right hi.le hu).trans (heights_add m p i 1)

def move (m p : ℕ) (x : Seqs) : Seqs where
  toFun i := weight m p i * x (i+1)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have hu := zero_at_infty x
    rw [cocompact_eq_atTop] at hu ⊢
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (hu.comp (tendsto_add_atTop_nat 1)))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_bound m p i)

def shift (m p : ℕ) : Seqs →L[ℂ] Seqs := by
  let L : Seqs →ₗ[ℂ] Seqs :=
    { toFun := move m p
      map_add' := fun x y => ZeroAtInftyContinuousMap.ext (fun i => mul_add _ _ _)
      map_smul' := fun a x => ZeroAtInftyContinuousMap.ext
        (fun i => mul_left_comm (weight m p i) a (x (i+1))) }
  refine L.mkContinuous 1 (fun x => sup_bound (by positivity) ?_)
  intro n
  change ‖weight m p n * x (n+1)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (weight_bound m p n) (pointwise x _) (norm_nonneg _) zero_le_one

theorem shift_apply (m p : ℕ) (x : Seqs) (i : ℕ) :
    shift m p x i = weight m p i * x (i+1) := rfl

end MathLab.Delay
