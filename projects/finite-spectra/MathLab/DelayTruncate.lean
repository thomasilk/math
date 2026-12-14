import MathLab.DelayPower

/-! A closed linear subspace containing each supported coordinate vector contains the whole sequence. Only uniform approximation by finite truncations is used. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {M : Submodule ℂ Seqs}

theorem spike_apply (k i : ℕ) : spike k i = if i = k then 1 else 0 := rfl

theorem first_terms (x : Seqs) (k : ℕ) (h : ∀ i < k, x i ≠ 0 → spike i ∈ M) :
    ∃ z ∈ M, ∀ i, z i = if i < k then x i else 0 := by
  induction k with
  | zero =>
    refine ⟨0,M.zero_mem,fun i => ?_⟩
    rw [ite_eq_right (by omega)]
    rfl
  | succ k ih =>
    obtain ⟨z,hz,he⟩ := ih (fun i hi => h i (by omega))
    have hu : x k • spike k ∈ M := by
      by_cases hh : x k = 0
      · rw [hh, zero_smul]; exact M.zero_mem
      exact M.smul_mem _ (h k (Nat.lt_succ_self k) hh)
    refine ⟨z+x k • spike k,M.add_mem hz hu, fun i => ?_⟩
    rw [ZeroAtInftyContinuousMap.add_apply, he, ZeroAtInftyContinuousMap.smul_apply,
      spike_apply, smul_eq_mul]
    by_cases hi : i = k
    · simp [hi]
    rw [ite_eq_right hi, mul_zero, add_zero]
    split_ifs <;> first | rfl | omega

theorem supported_mem (hc : IsClosed (M : Set Seqs)) {x : Seqs}
    (h : ∀ i, x i ≠ 0 → spike i ∈ M) : x ∈ M := by
  apply show x ∈ closure (M : Set Seqs) → x ∈ M from fun hu => (hc.closure_eq ▸ hu : x ∈ (M : Set Seqs))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have ht := zero_at_infty x
  rw [cocompact_eq_atTop, Metric.tendsto_atTop] at ht
  obtain ⟨k,hk⟩ := ht (ε/2) (half_pos hε)
  obtain ⟨z,hz,he⟩ := first_terms (M:=M) x k (fun i _ => h i)
  refine ⟨z,hz,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (sup_bound (half_pos hε).le ?_) (half_lt_self hε)
  intro i
  rw [ZeroAtInftyContinuousMap.sub_apply, he]
  split
  · rw [sub_self, norm_zero]
    exact (half_pos hε).le
  · simpa only [dist_zero_right, sub_zero] using (hk i (by omega)).le

end MathLab.Delay
