import MathLab.DelayTruncate
import MathLab.DelayRatio

/-! Subtract finitely many earlier coordinates and normalize. One more step on the same residue class costs a factor tending to zero. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {d t k : ℕ} {M : Submodule ℂ Seqs}

theorem track_tail (ht : t ≤ d) (s k i : ℕ) (hi : (d+1)*k+t < i) :
    ‖track d t s i‖ ≤ amount s (k+1) := by
  by_cases hn : track d t s i = 0
  · rw [hn, norm_zero]
    exact (amount_pos _ _).le
  have he := Nat.div_add_mod i (d+1)
  rw [track_residue ht s hn] at he
  have hl : k < i/(d+1) := Nat.lt_of_mul_lt_mul_left (show (d+1)*k < (d+1)*(i/(d+1)) by omega)
  rw [← he, track_norm ht]
  exact amount_anti _ hl

theorem isolate (hc : IsClosed (M : Set Seqs)) (ht : t ≤ d)
    (hu : ∀ s, track d t s ∈ M) (k : ℕ) : spike ((d+1)*k+t) ∈ M := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let j := (d+1)*k+t
    apply show spike j ∈ closure (M : Set Seqs) → spike j ∈ M from fun hu =>
      (hc.closure_eq ▸ hu : spike j ∈ (M : Set Seqs))
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨s,hs⟩ := exists_nat_gt (((k:ℝ)+1)/ε)
    let v := track d t s
    have hv : ‖v j‖ = amount s k := track_norm ht s k
    have hn : v j ≠ 0 := norm_pos_iff.mp (hv.symm ▸ amount_pos s k)
    have hf (i : ℕ) (hi : i < j) (h : v i ≠ 0) : spike i ∈ M := by
      have he := Nat.div_add_mod i (d+1)
      rw [track_residue ht s h] at he
      have hl : i/(d+1) < k := by
        apply Nat.lt_of_mul_lt_mul_left (a:=d+1)
        unfold j at hi
        omega
      exact he ▸ ih _ hl
    obtain ⟨z,hz,he⟩ := first_terms v j hf
    let u := (v j)⁻¹ • (v-z)
    refine ⟨u,M.smul_mem _ (M.sub_mem (hu s) hz),?_⟩
    rw [dist_eq_norm]
    have hb : ((k:ℝ)+1)/(k+s+2:ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hs
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    apply lt_of_le_of_lt (sup_bound (by positivity) ?_) hb
    intro i
    change ‖(spike j - (v j)⁻¹ • (v-z)) i‖ ≤ _
    rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
      ZeroAtInftyContinuousMap.sub_apply, he, spike_apply, smul_eq_mul]
    rcases lt_trichotomy i j with hi|hi|hi
    · rw [ite_eq_right hi.ne, ite_eq_left hi, sub_self, mul_zero, sub_self, norm_zero]
      positivity
    · subst i
      rw [ite_eq_left rfl, ite_eq_right (lt_irrefl j), sub_zero, inv_mul_cancel₀ hn,
        sub_self, norm_zero]
      positivity
    · rw [ite_eq_right hi.ne', ite_eq_right hi.not_gt, sub_zero, zero_sub, norm_neg, norm_mul,
        norm_inv, hv, inv_mul_eq_div, div_le_iff₀ (amount_pos s k), ← amount_succ]
      exact track_tail ht s k i hi

end MathLab.Delay
