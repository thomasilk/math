import MathLab.PolePrefix

/-! Use the transpose of the backward shift on the continuous dual of c₀. Every vector of the coordinate basis is in the range of the backward shift. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

abbrev Dual := Seqs →L[ℂ] ℂ

-- Shorten typeclass search for operators on this concrete dual space.
scoped instance (priority := high) dualGroup : NormedAddCommGroup Dual :=
  inferInstanceAs (NormedAddCommGroup (Seqs →L[ℂ] ℂ))
scoped instance (priority := high) dualSpace : NormedSpace ℂ Dual :=
  inferInstanceAs (NormedSpace ℂ (Seqs →L[ℂ] ℂ))

def point (i : ℕ) : Dual :=
  LinearMap.mkContinuous
    ({ toFun := fun x : Seqs => x i
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Seqs →ₗ[ℂ] ℂ) 1
    (fun x => (pointwise x i).trans (one_mul ‖x‖).symm.le)

def measureAt (x : Seqs) : Dual →L[ℂ] ℂ := by
  let f : Dual →ₗ[ℂ] ℂ :=
    ({ toFun := fun v : Dual => v x
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Dual →ₗ[ℂ] ℂ)
  exact f.mkContinuous ‖x‖ (fun v : Dual => (v.le_opNorm _).trans_eq (mul_comm _ _))

def forward (d k : ℕ) : Dual →L[ℂ] Dual := by
  let A := prefixShift d k
  let f : Dual →ₗ[ℂ] Dual :=
    ({ toFun := fun v : Dual => v.comp A
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Dual →ₗ[ℂ] Dual)
  refine f.mkContinuous ‖A‖ ?_
  intro v
  exact (v.opNorm_comp_le A).trans_eq (mul_comm _ _)

theorem point_ne (i : ℕ) : point i ≠ 0 := by
  intro he
  have hh : spike i i = 0 := DFunLike.congr_fun he (spike i)
  simp [spike_apply] at hh

theorem measureAt_apply (x : Seqs) (v : Dual) : measureAt x v = v x := rfl
theorem point_apply (i : ℕ) (x : Seqs) : point i x = x i := rfl
theorem forward_apply (d k : ℕ) (v : Dual) (x : Seqs) :
    forward d k v x = v (prefixShift d k x) := rfl

theorem forward_power (d k n : ℕ) (v : Dual) (x : Seqs) :
    (forward d k^n) v x = v ((prefixShift d k^n) x) := by
  induction n generalizing x with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,forward_apply,ih,pow_succ,mul_apply_eq_comp]

theorem forward_norm (d k n : ℕ) : ‖forward d k ^ n‖ ≤ (lengthWeight d k n)⁻¹ := by
  apply le_trans _ (prefix_norm d k n)
  refine ContinuousLinearMap.opNorm_le_bound (forward d k ^ n) (norm_nonneg (prefixShift d k ^ n)) ?_
  intro v
  have he : (forward d k^n) v = v.comp (prefixShift d k^n) :=
    ContinuousLinearMap.ext (forward_power d k n v)
  rw [he,mul_comm]
  exact v.opNorm_comp_le _

theorem spike_det {v : Dual} (h : ∀ i, v (spike i) = 0) : v = 0 := by
  ext x
  exact supported_mem (M:=v.toLinearMap.ker) v.isClosed_ker (x:=x) (fun i _ => h i)

theorem forward_inj (d k : ℕ) : Function.Injective (forward d k) := by
  intro u v he
  apply sub_eq_zero.mp
  apply spike_det
  intro i
  have hh : prefixShift d k (spike (i+1)) = stepWeight d k i • spike i := by
    apply ZeroAtInftyContinuousMap.ext
    intro j
    rw [prefix_apply,ZeroAtInftyContinuousMap.smul_apply,smul_eq_mul,spike_apply,spike_apply]
    by_cases h : j = i
    · simp [h]
    simp [h]
  have hu : forward d k (u-v) = 0 := by rw [map_sub,he,sub_self]
  have hv : forward d k (u-v) (spike (i+1)) = 0 := DFunLike.congr_fun hu _
  rw [forward_apply,hh,map_smul] at hv
  exact (smul_eq_zero.mp hv).resolve_left (step_ne d k i)

end MathLab.Pole
