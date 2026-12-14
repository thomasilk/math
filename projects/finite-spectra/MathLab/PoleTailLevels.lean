import MathLab.PoleTails
import MathLab.PoleCapacity

/-! The zero kernels consume precisely the last coordinates of the finite prefix. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

def closedLoop (d k : ℕ) := add (forward d k) (gauge d k) (point k)

theorem tail_before (d k j : ℕ) (hj : j+1 ≤ k) (v : Dual)
    (h : closedLoop d k v ∈ tailSpace (j+1)) : v ∈ tailSpace j := by
  intro i hi
  have he := h (i+1) (by omega)
  rw [closedLoop,feedback,add_apply,later_read,smul_apply,point_apply,spike_apply,
    ite_eq_right (by omega : k ≠ i+1),smul_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (step_ne d k i)

theorem tail_after (d k j : ℕ) (hj : j ≤ k) (v : Dual) :
    (closedLoop d k^j) v ∈ tailSpace j := by
  induction j with
  | zero => rw [tail_all]; exact Submodule.mem_top
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change add _ _ _ _ ∈ _
    rw [feedback]
    exact (tailSpace _).add_mem (tail_step _ _ (ih (by omega)))
      ((tailSpace _).smul_mem _ ((tail_point _ _).mpr hj))

theorem gauge_room (d k n : ℕ) : room (closedLoop d k) n ↔ n ≤ k := by
  refine ⟨?_,fun h => room_short (front_room d k) h⟩
  intro h
  by_contra! hn
  obtain ⟨u,hu,he⟩ := h k hn
  let v := (closedLoop d k^k) u
  have hv : closedLoop d k v = 0 := by
    unfold v
    rw [←mul_apply_eq_comp,←pow_succ']
    exact hu
  have hh : forward d k v (spike k) = 0 :=
    tail_step d k (tail_after d k k le_rfl u) k (Nat.lt_succ_self _)
  have heq : closedLoop d k v (spike k) = 0 := DFunLike.congr_fun hv _
  rw [closedLoop,feedback,add_apply,smul_apply,point_apply,spike_apply,ite_eq_left rfl,
    hh,zero_add,smul_eq_mul,mul_one] at heq
  exact seen (forward_inj d k) hv he heq

theorem point_killed (d k n : ℕ) (hn : 0 < n) (hl : n ≤ k) :
    (closedLoop d k^n) (point (k-n)) = 0 := by
  have he : (closedLoop d k^(k-n)) (point 0) = point (k-n) :=
    front_power d (by omega)
  rw [←he,←mul_apply_eq_comp,←pow_add,Nat.add_sub_of_le hl]
  obtain _|k := k
  · omega
  rw [pow_succ',mul_apply_eq_comp,closedLoop,gauge,front_power d (Nat.lt_succ_self k),feedback,
    front_shift d (Nat.lt_succ_self k),measureAt_apply,point_apply,pad_apply,
    ite_eq_left (Nat.lt_succ_self k),ite_eq_left rfl,neg_one_smul,add_neg_cancel]

theorem null_tail (d k n j : ℕ) (hn : n ≤ k) (hj : j ≤ k) :
    null (closedLoop d k) n ≤ tailSpace j ↔ j ≤ k-n := by
  constructor
  · intro h
    by_cases hz : n = 0
    · simpa only [hz,Nat.sub_zero] using hj
    exact (tail_point _ _).mp (h (mem_null.mpr (point_killed d k n (Nat.pos_of_ne_zero hz) hn)))
  intro h v hv
  have hv' := mem_null.mp hv
  clear hv
  change v ∈ tailSpace j
  induction n generalizing j v with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hv'
    rw [hv']
    exact (tailSpace _).zero_mem
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hv'
    have hh : closedLoop d k v ∈ tailSpace (j+1) := by
      exact ih (j:=j+1) (by omega) (by omega) (by omega) hv'
    exact tail_before d k j (by omega) v hh

end MathLab.Pole
