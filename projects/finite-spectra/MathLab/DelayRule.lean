import MathLab.DelayPulse
import MathLab.DelayTiming

/-! A complete test for invariance under all products of a prescribed length. For periodic nonzero moments the gcd alone controls which ranks must be included. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {M : Submodule ℂ H} {r m g : ℕ}

def rule (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (g : ℕ) (M : Submodule ℂ H) : Prop :=
  ∀ y ∈ M, ∀ k j : ℕ, φ ((T^k) y) ≠ 0 → g ∣ k+j+1 → (T^j) x ∈ M

theorem two_pulses (hr : 0 < r) (hm : 0 < m)
    (hs : ∀ i : ℕ, m ∣ i+1 → φ ((T^i) x) ≠ 0)
    (hp : preserves T (φ.smulRight x) r M) : rule T φ x (r.gcd m) M := by
  intro y hy k j hk hd
  obtain ⟨a,b,ha,hb,hj⟩ := timings hr hm hd
  have hu := hp.pulse hy hk ha
  refine hp.pulse (k:=b) hu ?_ hj
  rw [← mul_apply_eq_comp, ← pow_add, add_comm]
  exact hs _ hb

theorem rule.next (hu : rule T φ x g M)
    (hs : ∀ i : ℕ, φ ((T^i) x) ≠ 0 → g ∣ i+1)
    (a : ℕ → ℂ) {y : H} (hy : y ∈ M) (n i j : ℕ) (hd : g ∣ n+i+j+1)
    (hn : φ ((T^i) (block T (φ.smulRight x) a y n)) ≠ 0) : (T^j) x ∈ M := by
  induction n generalizing i with
  | zero =>
    rw [zero_add] at hd
    exact hu y hy i j hn hd
  | succ n ih =>
    rw [block, map_add, map_smul, ContinuousLinearMap.smulRight_apply, map_smul, map_add,
      map_smul, map_smul] at hn
    by_cases he : φ ((T^i) (T (block T (φ.smulRight x) a y n))) = 0
    · rw [he, zero_add] at hn
      have hv : φ ((T^i) x) ≠ 0 := by
        intro hz
        exact hn (by rw [hz, smul_zero, smul_zero])
      have hf : φ (block T (φ.smulRight x) a y n) ≠ 0 := by
        intro hz
        exact hn (by rw [hz, zero_smul, smul_zero])
      have hc : g ∣ n+0+j+1 := by
        rw [show n+1+i+j+1 = (i+1)+(n+0+j+1) by omega] at hd
        exact (Nat.dvd_add_right (hs i hv)).mp hd
      exact ih 0 hc (by rwa [pow_zero, one_apply_eq_self])
    · apply ih (i+1)
      · rwa [show n+(i+1)+j+1 = n+1+i+j+1 by omega]
      · rwa [pow_succ, mul_apply_eq_comp]

theorem rule.sufficient (hu : rule T φ x g M)
    (hs : ∀ i : ℕ, φ ((T^i) x) ≠ 0 → g ∣ i+1)
    (hr : g ∣ r) (ht : stable (T^r) M) :
    preserves T (φ.smulRight x) r M := by
  intro a y hy
  have he (n j : ℕ) (hn : n+j = r) :
      (T^j) (block T (φ.smulRight x) a y n) ∈ M := by
    induction n generalizing j with
    | zero =>
      rw [zero_add] at hn
      rw [block, hn]
      exact ht y hy
    | succ n ih =>
      rw [block, map_add, map_smul, ContinuousLinearMap.smulRight_apply, map_smul]
      apply M.add_mem
      · rw [← mul_apply_eq_comp, ← pow_succ]
        exact ih (j+1) (by omega)
      · apply M.smul_mem
        by_cases hz : φ (block T (φ.smulRight x) a y n) = 0
        · rw [hz, zero_smul]
          exact M.zero_mem
        apply M.smul_mem
        apply hu.next hs a hy n 0
        · rwa [show n+0+j+1 = r by omega]
        · rwa [pow_zero, one_apply_eq_self]
  simpa only [pow_zero, one_apply_eq_self] using he r 0 rfl

theorem block_iff (hr : 0 < r) (hm : 0 < m)
    (hs : ∀ i : ℕ, φ ((T^i) x) ≠ 0 ↔ m ∣ i+1) :
    preserves T (φ.smulRight x) r M ↔
      stable (T^r) M ∧ rule T φ x (r.gcd m) M := by
  constructor
  · intro hp
    refine ⟨?_, two_pulses hr hm (fun i => (hs i).mpr) hp⟩
    intro y hy
    rw [← block_zero T (φ.smulRight x)]
    exact hp 0 y hy
  · rintro ⟨ht,hu⟩
    exact hu.sufficient (fun i hi => (Nat.gcd_dvd_right r m).trans ((hs i).mp hi))
      (Nat.gcd_dvd_left _ _) ht

end MathLab.Delay
