import MathLab.PoleTails
import MathLab.PoleDualDensity

/-! Invariant subspaces containing one coordinate contain a whole tail. Only a finite chain can lie above that tail. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000
variable {M : Submodule ℂ Dual} {d k r : ℕ}

theorem contains_tail (hc : IsClosed (M : Set Dual)) (hs : stable (forward d k) M)
    (h : point r ∈ M) : tailSpace r ≤ M := by
  have hp (j : ℕ) (hj : r ≤ j) : point j ∈ M := by
    induction j, hj using Nat.le_induction with
    | base => exact h
    | succ i _ ih =>
      have he : forward d k (point i) = stepWeight d k i • point (i+1) := by
        apply ContinuousLinearMap.ext
        intro v
        rw [forward_apply,point_apply,prefix_apply,smul_apply,point_apply,smul_eq_mul]
      exact (M.smul_mem_iff (step_ne d k i)).mp (he ▸ hs _ ih)
  intro v hv
  rw [←coords v]
  apply hc.mem_of_tendsto (dual_summable v).hasSum
  refine Eventually.of_forall (fun s => M.sum_mem (fun i _ => ?_))
  by_cases hi : r ≤ i
  · exact M.smul_mem _ (hp i hi)
  rw [hv i (by omega),zero_smul]
  exact M.zero_mem

theorem one_earlier (hm : tailSpace (r+1) ≤ M) (hn : ¬tailSpace r ≤ M)
    {v : Dual} (hv : v ∈ M) (hu : forward d k v ∈ tailSpace (r+1)) :
    v ∈ tailSpace (r+1) := by
  have hp (i : ℕ) (hi : i < r) : v (spike i) = 0 := by
    have hh := hu (i+1) (by omega)
    rw [later_read] at hh
    exact (mul_eq_zero.mp hh).resolve_left (step_ne _ _ _)
  have he : v (spike r) = 0 := by
    by_contra ht
    apply hn
    intro w hw
    let a := w (spike r) / v (spike r)
    have h : w - a • v ∈ tailSpace (r+1) := by
      intro i hi
      rw [sub_apply,smul_apply,smul_eq_mul]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi'
      · rw [show a = _ from rfl,div_mul_cancel₀ _ ht,sub_self]
      rw [hp i hi',hw i hi',mul_zero,sub_zero]
    simpa only [sub_add_cancel] using M.add_mem (hm h) (M.smul_mem a hv)
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi'
  · exact he
  exact hp _ hi'

theorem tail_classes (hs : stable (forward d k) M)
    (hm : tailSpace r ≤ M) : ∃ j ≤ r, M = tailSpace j := by
  induction r with
  | zero =>
    rw [tail_all] at hm
    exact ⟨0,le_rfl, (top_le_iff.mp hm).trans tail_all.symm⟩
  | succ r ih =>
    by_cases h : tailSpace r ≤ M
    · obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j,by omega,he⟩
    refine ⟨r+1,le_rfl,le_antisymm ?_ hm⟩
    intro v hv
    have up (n : ℕ) : (forward d k^n) v ∈ tailSpace n := by
      induction n with
      | zero => rw [tail_all];exact Submodule.mem_top
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp]
        exact tail_step d k ih
    have down (n : ℕ) (hh : (forward d k^n) v ∈ tailSpace (r+1)) : v ∈ tailSpace (r+1) := by
      induction n with
      | zero => simpa only [pow_zero,one_apply_eq_self] using hh
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp] at hh
        exact ih (one_earlier hm h (steps_in hs hv _) hh)
    exact down _ (up (r+1))

end MathLab.Pole
