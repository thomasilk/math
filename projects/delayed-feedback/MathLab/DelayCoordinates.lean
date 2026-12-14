import MathLab.DelayDetected
import MathLab.DelayIsolate

/-! Every union of residue classes modulo the gcd gives a closed invariant coordinate space. Conversely a single detected coordinate forces the full class of coordinate vectors. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {d r : ℕ} {M : Submodule ℂ Seqs}

def coordinates (g : ℕ) (S : Set ℕ) : Submodule ℂ Seqs where
  carrier := {y | ∀ k : ℕ, y k ≠ 0 → k%g ∈ S}
  zero_mem' := by intro k hk; exact (hk rfl).elim
  add_mem' := by
    intro x y hx hy k hk
    by_cases h : x k = 0
    · apply hy k
      rwa [ZeroAtInftyContinuousMap.add_apply, h, zero_add] at hk
    · exact hx k h
  smul_mem' := by
    intro a y hy k hk
    apply hy k
    intro he
    exact hk (by rw [ZeroAtInftyContinuousMap.smul_apply, he, smul_zero])

theorem coordinates_closed (g : ℕ) (S : Set ℕ) : IsClosed (coordinates g S : Set Seqs) := by
  have he : (coordinates g S : Set Seqs) = ⋂ k : ℕ, ⋂ _ : k%g ∉ S, {y : Seqs | y k = 0} := by
    ext y
    simp only [mem_iInter, Set.mem_ofPred]
    change (∀ k : ℕ, y k ≠ 0 → k%g ∈ S) ↔ _
    exact forall_congr' fun k => by tauto
  rw [he]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  have h : {y : Seqs | y k = 0} = {y | observe ((device 0 ^ k) y) = 0} := by
    ext y
    simp only [Set.mem_ofPred]
    exact not_iff_not.mp (detects 0 k y).symm
  rw [h]
  exact isClosed_eq (observe.continuous.comp ((device 0^k).continuous)) continuous_const

theorem coordinates_preserved (hr : 0 < r) (d : ℕ) (S : Set ℕ) :
    preserves (device d) (injection d) r (coordinates (r.gcd (d+1)) S) := by
  rw [injection, block_iff hr (Nat.succ_pos d) (period d)]
  constructor
  · intro y hy k hk
    have hu := hy (k+r) ((detects_power d r k y).mp hk)
    have he := ((Nat.gcd_dvd_left r (d+1)).modEq_zero_nat).add_left k
    rw [add_zero] at he
    exact (show (k+r)%(r.gcd (d+1)) = k%(r.gcd (d+1)) from he) ▸ hu
  · intro y hy k j hk hd i hi
    have hu := hy k ((detects d k y).mp hk)
    have hv := (Nat.gcd_dvd_right r (d+1)).trans ((powered_input d j i).mp hi)
    have he := hd.modEq_zero_nat.trans hv.modEq_zero_nat.symm
    have hh := Nat.ModEq.add_right_cancel' j (Nat.ModEq.add_right_cancel' 1 he)
    exact (show k%(r.gcd (d+1)) = i%(r.gcd (d+1)) from hh) ▸ hu

theorem whole_class (hr : 0 < r) (hc : IsClosed (M : Set Seqs))
    (h : preserves (device d) (injection d) r M)
    {y : Seqs} (hy : y ∈ M) {k : ℕ} (hk : y k ≠ 0)
    {i : ℕ} (hi : k ≡ i [MOD r.gcd (d+1)]) : spike i ∈ M := by
  have hu := ((block_iff hr (Nat.succ_pos d) (period d)).mp h).2
  let t := i%(d+1)
  have ht : t ≤ d := Nat.le_of_lt_succ (Nat.mod_lt i (Nat.succ_pos d))
  have he : k ≡ t [MOD r.gcd (d+1)] := by
    apply hi.trans
    exact (Nat.ModEq.of_dvd (Nat.gcd_dvd_right _ _) (Nat.mod_modEq i (d+1))).symm
  have hm (s : ℕ) : track d t s ∈ M := by
    apply hu y hy k _ ((detects d k y).mpr hk)
    refine (((he.add_right _).add_right 1).dvd_iff (dvd_refl _)).mpr ?_
    rw [show t+((d+1)*s+(d-t))+1 = (d+1)*(s+1) by rw [Nat.mul_succ]; omega]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have hh := isolate hc ht hm (i/(d+1))
  unfold t at hh
  rwa [Nat.div_add_mod] at hh

end MathLab.Delay
