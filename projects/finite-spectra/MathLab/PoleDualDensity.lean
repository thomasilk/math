import MathLab.PoleDualSum
import MathLab.PolePreserve

/-! Every closed invariant subspace of the forward shift containing the zeroth coordinate contains the entire dual. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

theorem coords (v : Dual) : ∑' i, v (spike i) • point i = v := by
  apply sub_eq_zero.mp
  apply spike_det
  intro i
  have hh := (measureAt (spike i)).hasSum (dual_summable v).hasSum
  have hu : HasSum (fun j => if i = j then v (spike i) else 0) (v (spike i)) :=
    hasSum_ite_eq' i _
  have he : (fun j => measureAt (spike i) (v (spike j) • point j)) =
      (fun j => if i = j then v (spike i) else 0) := by
    funext j
    rw [map_smul,measureAt_apply,point_apply,spike_apply,smul_eq_mul]
    by_cases hj : i = j
    · simp [hj]
    · simp [hj,Ne.symm hj]
  rw [he] at hh
  rw [sub_apply,sub_eq_zero]
  exact hh.unique hu

theorem points_dense {M : Submodule ℂ Dual} (hc : IsClosed (M : Set Dual))
    (h : ∀ i, point i ∈ M) : M = ⊤ := by
  apply top_unique
  intro v _
  rw [←coords v]
  exact hc.mem_of_tendsto (dual_summable v).hasSum
    (Eventually.of_forall (fun s => M.sum_mem (fun i _ => M.smul_mem _ (h i))))

theorem forward_dense (d k : ℕ) {M : Submodule ℂ Dual} (hc : IsClosed (M : Set Dual))
    (hs : stable (forward d k) M) (h : point 0 ∈ M) : M = ⊤ := by
  apply points_dense hc
  intro i
  induction i with
  | zero => exact h
  | succ i ih =>
    have he : forward d k (point i) = stepWeight d k i • point (i+1) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [forward_apply,point_apply,prefix_apply,smul_apply,point_apply,smul_eq_mul]
    exact (M.smul_mem_iff (step_ne d k i)).mp (he ▸ hs _ ih)

end MathLab.Pole
