import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Real traces and positive operators for a finite-dimensional filling problem.
All operators act on a finite-dimensional complex inner product space.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →ₗ[ℂ] E

def tr (X : Op) : ℝ := (LinearMap.trace ℂ E X).re

theorem tr_one [FiniteDimensional ℂ E] : tr (1 : Op) = finrank ℂ E := by simp [tr]

theorem tr_zero : tr (0 : Op) = 0 := by simp [tr]

theorem tr_add (X Y : Op) : tr (X + Y) = tr X + tr Y := by simp [tr]
theorem tr_sub (X Y : Op) : tr (X - Y) = tr X - tr Y := by simp [tr]

theorem tr_smul (t : ℝ) (X : Op) : tr (t • X) = t * tr X := by
  simp only [tr, LinearMap.map_smul_of_tower, Complex.smul_re, smul_eq_mul]

theorem tr_sum {ι : Type*} (s : Finset ι) (V : ι → Op) :
    tr (∑ i ∈ s, V i) = ∑ i ∈ s, tr (V i) := by
  rw [tr, map_sum, Complex.re_sum]
  rfl

theorem tr_comm (X Y : Op) : tr (X * Y) = tr (Y * X) := by
  simp only [tr, LinearMap.trace_mul_comm ℂ X Y]

theorem tr_cycle (X Y Z : Op) : tr (X * Y * Z) = tr (Z * X * Y) := by
  simp only [tr, LinearMap.trace_mul_cycle ℂ X Y Z]

theorem tr_nonneg {X : Op} (hX : X.IsPositive) : 0 ≤ tr X :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

variable [FiniteDimensional ℂ E]

theorem tr_pair {X Y : Op} (hX : X.IsPositive) (hY : Y.IsPositive) :
    0 ≤ tr (X * Y) := by
  rw [tr, trace_eq_sum_inner _ (hY.isSymmetric.eigenvectorBasis rfl), Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Module.End.mul_apply, hY.isSymmetric.apply_eigenvectorBasis, map_smul,
    inner_smul_right]
  change 0 ≤ ((↑(hY.isSymmetric.eigenvalues rfl i) : ℂ) * _).re
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hY.nonneg_eigenvalues _ _) (hX.re_inner_nonneg_right _)

theorem adj_mul (X Y : Op) : adjoint (X * Y) = adjoint Y * adjoint X :=
  LinearMap.adjoint_comp _ _

theorem pos_pow {B : Op} (hB : B.IsPositive) (k : ℕ) : (B ^ k).IsPositive := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hB
  | more n h _ =>
    have he : (B * B ^ n * B.adjoint).IsPositive := h.conj_adjoint B
    rwa [hB.adjoint_eq, ← pow_succ', ← pow_succ] at he

theorem proj_symm (V : Submodule ℂ E) :
    (V.starProjection.toLinearMap).IsSymmetric := V.starProjection_isSymmetric

def proj (V : Submodule ℂ E) : Op := V.starProjection.toLinearMap

theorem proj_adj (V : Submodule ℂ E) : (proj V).adjoint = proj V :=
  (proj_symm V).adjoint_eq

theorem proj_sub {V W : Submodule ℂ E} (h : W ≤ V) : proj V * proj W = proj W := by
  ext x
  exact V.starProjection_eq_self_iff.mpr (h (W.starProjection_apply_mem x))

theorem proj_sq (V : Submodule ℂ E) : proj V * proj V = proj V := proj_sub le_rfl

theorem proj_trace (V : Submodule ℂ E) : tr (proj V) = finrank ℂ V := by
  let p := V.orthogonalProjectionOnto.toLinearMap
  have he : p ∘ₗ V.subtype = 1 := by
    apply LinearMap.ext
    intro x
    exact V.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hf : proj V = V.subtype ∘ₗ p := rfl
  rw [hf, tr, LinearMap.trace_comp_comm', he, trace_one]
  simp

end MathLab.Fill
