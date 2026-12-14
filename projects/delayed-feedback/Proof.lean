import Questions
import MathLab.DelayBinary
import MathLab.DelayBoundary
import MathLab.DelayCount
import MathLab.DelayKernel
import MathLab.DelayLadder
import MathLab.DelayPeriodic

/-! Conclusions for the independent statements in Questions.lean. -/
namespace Proof
open Questions MathLab MathLab.Delay
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem tau_eq (T : X →L[ℂ] X) (m : ℕ) : tau T m = lowerRate (T^m) := by
  simp only [tau, pow_mul, lowerRate, MathLab.rate]

private theorem has_iff (T : X →L[ℂ] X) : hasPart T ↔ ¬ NoMiddle T := by
  constructor
  · rintro ⟨M,⟨hb,ht,hc⟩,hs⟩ h
    exact (h M hc hs).elim hb ht
  · intro hn
    unfold NoMiddle at hn
    push Not at hn
    obtain ⟨M,hc,hs,hb,ht⟩ := hn
    exact ⟨M,⟨hb,ht,hc⟩,hs⟩

private theorem shared_iff (T F : X →L[ℂ] X) : shared T F ↔ share T F := by
  constructor
  · rintro ⟨M,hm,ht,hp⟩
    refine ⟨M,hm,ht,fun y hy => ?_⟩
    have hu := M.sub_mem (hp y hy) (ht y hy)
    rwa [add_apply, add_sub_cancel_left] at hu
  · rintro ⟨M,hm,ht,hf⟩
    refine ⟨M,hm,ht,fun y hy => ?_⟩
    rw [add_apply]
    exact M.add_mem (ht y hy) (hf y hy)

private theorem all_iff (T F : X →L[ℂ] X) (r : ℕ) (M : Submodule ℂ X) :
    allBlocks T F r M ↔ preserves T F r M := by
  have he (a : ℕ → ℂ) (y : X) (n : ℕ) : run T F a y n = block T F a y n := by
    induction n with
    | zero => rfl
    | succ k ih => rw [run,block,ih]
  simp only [allBlocks, he, preserves]

private theorem blocks_iff (T F : X →L[ℂ] X) (r : ℕ) :
    sharesBlock T F r ↔ shareAt T F r := by
  simp only [sharesBlock, shareAt, all_iff, part, middle]

theorem binary_test (T F : X →L[ℂ] X) (r : ℕ) (M : Submodule ℂ X) :
    (∀ y ∈ M, binaryWords T F M r y) ↔ allBlocks T F r M := by
  have he (n : ℕ) (y : X) : binaryWords T F M n y ↔ binary T F M n y := by
    induction n generalizing y with
    | zero => rfl
    | succ k ih => rw [binaryWords,binary,ih,ih]
  simp only [he, binary_preserves, all_iff]

theorem moment_rule (T : X →L[ℂ] X) (x : X) (ξ : X →L[ℂ] ℂ) (m r : ℕ) :
    MomentRule T x ξ m r := by
  intro hm hr hs M
  rw [all_iff]
  exact block_iff hr hm hs

theorem lengths_from_moments (T : X →L[ℂ] X) (x : X) (ξ : X →L[ℂ] ℂ) (m r : ℕ)
    (hm : 0 < m) (hr : 0 < r) (hx : x ≠ 0) (hf : ξ ≠ 0)
    (hs : ∀ i : ℕ, ξ ((T^i) x) ≠ 0 ↔ m ∣ i+1) :
    sharesBlock T (ξ.smulRight x) r ↔ shared T (ξ.smulRight x) ∨ 1 < r.gcd m := by
  rw [blocks_iff, shared_iff]
  exact period_iff hr hm hx hf hs

section Complete
variable [CompleteSpace X]

theorem higher_powers (T : X →L[ℂ] X) (m k : ℕ) (hk : m < k)
    (h : tau T m ≠ ⊤) : tau T k = 0 := by
  rw [tau_eq] at h ⊢
  exact smaller_rate hk h

theorem rigidity (T : X →L[ℂ] X) (m : ℕ) : Rigidity T m := by
  intro hm h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [tau_eq] at h ⊢
  have ht := quasi_of_pow (lowerRate.finite_quasi h)
  refine ⟨Quasi.iff_radius_zero.mp ht, fun x ξ hz => ?_⟩
  rw [← Quasi.iff_radius_zero]
  exact ⟨⟨fun hp => (normal (d:=d) h hz hp).1,
      fun he => (power_exp (d:=d) (b:=ξ ((T^d) x)) ht he).1⟩,
    fun hp => ⟨(normal (d:=d) h hz hp).2, stability_cases (d:=d) h hz hp,
      fun hb => support_iff (d:=d) h hz hp hb⟩⟩

theorem one_step (T F : X →L[ℂ] X) (m : ℕ) : OneStep T F m := by
  intro hm h hr hz hp
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [tau_eq] at h
  obtain ⟨M,hM,ht,he,hf⟩ := zero_rate (d:=d) h hr hz (Quasi.iff_radius_zero.mpr hp)
  refine ⟨M,hM,⟨he,hf⟩,fun a y hy => ?_⟩
  rw [add_apply, smul_apply, hf y hy, smul_zero, add_zero]
  exact ht y hy

theorem one_test (T : X →L[ℂ] X) (m : ℕ) : OneTest T m := by
  intro hm h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [tau_eq] at h
  simp only [has_iff, ← Quasi.iff_radius_zero]
  exact equivalent (d:=d) h

theorem square_test (T : X →L[ℂ] X) : SquareTest T := by
  intro h
  rw [tau_eq] at h
  simp only [has_iff, ← Quasi.iff_radius_zero]
  exact square h

theorem square_conclusion (T F : X →L[ℂ] X) : SquareConclusion T F := by
  intro h hr hz hp
  rw [tau_eq] at h
  obtain ⟨M,hM,he,hf,hs⟩ := fixed_square h hr hz (Quasi.iff_radius_zero.mpr hp)
  exact ⟨M,hM,⟨he,hf⟩,hs⟩

theorem full_block (T F : X →L[ℂ] X) (m : ℕ) : FullBlock T F m := by
  intro hm h hr hz hp
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [tau_eq] at h
  obtain ⟨M,hM,he,hf,ht,ha⟩ := same_block (d:=d) (by omega) h hr hz (Quasi.iff_radius_zero.mpr hp)
  exact ⟨M,hM,⟨he,hf⟩,ht,(all_iff _ _ _ _).mpr ha⟩

theorem which_lengths (T F : X →L[ℂ] X) (m : ℕ) : WhichLengths T F m := by
  intro hm h hr hz hp r hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [tau_eq] at h
  rw [blocks_iff, shared_iff]
  exact lengths (d:=d) h hr hz (Quasi.iff_radius_zero.mpr hp) hn

private theorem operator_radius {T : X →L[ℂ] X} (h : Quasi T) :
    spectralRadius ℂ T = 0 := Quasi.iff_radius_zero.mp h

end Complete

theorem shift_rates (m p : ℕ) : ShiftRates m p := by
  intro hm hp
  refine ⟨shift m p, shift_apply m p, power_norm m p, fun k hk => ?_⟩
  rw [tau_eq]
  refine ⟨unbounded_rate hp,?_,small_rate hm⟩
  rintro rfl
  exact boundary_rate hk hp

theorem separation : Separation := by
  obtain ⟨hu,he,ht,hr,hz,hp⟩ := MathLab.Delay.compare
  refine ⟨shift 3 2, perturb, shift_apply _ _, ?_, ?_, ?_, operator_radius ht, hr,
    hz, operator_radius hp⟩
  · intro y i
    rw [perturb, ContinuousLinearMap.smulRight_apply, ZeroAtInftyContinuousMap.smul_apply,
      second_reading, spike_apply, smul_eq_mul]
    split <;> simp
  · rwa [tau_eq, pow_one]
  · rwa [tau_eq]

private theorem is_model (d : ℕ) : model (device d) (injection d) (d+1) :=
  ⟨shift_apply _ _, fun _ _ => rfl⟩

theorem sharp (m : ℕ) : Sharp m := by
  intro hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨device d, injection d, is_model d, injection_rank d, ?_, ?_, ?_,
    operator_radius (device_quasi d),
    operator_radius (exact_stability d).1, (exact_stability d).2, native d,
    mt (shared_iff _ _).mp (no_pair d), fun r hr => (blocks_iff _ _ _).trans (lengths_exact hr d)⟩
  · intro j hj
    exact (vanish_iff (feed_ne d) observe_ne _ j).mpr (measured_earlier d j hj)
  · change injection d * device d ^ d * injection d = _
    rw [injection, first_product, measured_first, one_smul]
  · rw [tau_eq]
    exact rate_equality d

theorem all_spaces (m : ℕ) : AllSpaces m := by
  intro hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨device d, injection d, is_model d, fun r hr => ⟨?_,?_⟩⟩
  · intro M
    rw [all_iff, classification hr]
    constructor
    · rintro ⟨S,hS,rfl⟩
      exact ⟨S,hS,fun _ => Iff.rfl⟩
    · rintro ⟨S,hS,h⟩
      exact ⟨S,hS,Submodule.ext h⟩
  · simp only [all_iff]
    exact number hr d

#print axioms binary_test
#print axioms moment_rule
#print axioms lengths_from_moments
#print axioms higher_powers
#print axioms rigidity
#print axioms one_step
#print axioms one_test
#print axioms square_test
#print axioms square_conclusion
#print axioms full_block
#print axioms which_lengths
#print axioms shift_rates
#print axioms separation
#print axioms sharp
#print axioms all_spaces
end Proof
