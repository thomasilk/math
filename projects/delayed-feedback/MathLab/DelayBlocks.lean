import MathLab.DelayCommon

/-! At a finite lower rate, delayed exceptional feedback gives a common proper closed subspace for every product of one full block of updates. The scalar may change at each step. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T F : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

def block (T F : H →L[ℂ] H) (a : ℕ → ℂ) (y : H) : ℕ → H
  | 0 => y
  | n+1 => T (block T F a y n) + a n • F (block T F a y n)

theorem until_last (a : ℕ → ℂ) {y : H} (he : ∀ j < d, F ((T^j) y) = 0)
    (n : ℕ) (hn : n ≤ d) : block T F a y n = (T^n) y := by
  induction n with
  | zero => rw [block, pow_zero, one_apply_eq_self]
  | succ k ih =>
    rw [block, ih (by omega), he k hn, smul_zero, add_zero, pow_succ', mul_apply_eq_comp]

def hidden (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (d : ℕ) : Submodule ℂ H where
  carrier := {y | ∀ k j : ℕ, j < d → φ ((T^j) (((T^(d+1))^k) y)) = 0}
  zero_mem' := by intro k j _; rw [map_zero, map_zero, map_zero]
  add_mem' := by
    intro x y hx hy k j hj
    rw [map_add, map_add, map_add, hx k j hj, hy k j hj, add_zero]
  smul_mem' := by
    intro c x hx k j hj
    rw [map_smul, map_smul, map_smul, hx k j hj, smul_zero]

theorem hidden_closed (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (d : ℕ) :
    IsClosed (hidden T φ d : Set H) := by
  have he : (hidden T φ d : Set H) = ⋂ k : ℕ, ⋂ j : ℕ, ⋂ _ : j < d,
      {y | φ ((T^j) (((T^(d+1))^k) y)) = 0} := by
    ext y
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [he]
  refine isClosed_iInter fun k => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_eq (φ.continuous.comp ((T^j).continuous.comp
    (((T^(d+1))^k).continuous))) continuous_const

theorem hidden_power (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (d : ℕ) :
    stable (T^(d+1)) (hidden T φ d) := by
  intro y hy k j hj
  have ht := hy (k+1) j hj
  rw [pow_succ (T^(d+1)) k, mul_apply_eq_comp] at ht
  exact ht

theorem hidden_block (hx : x ∈ hidden T φ d) (a : ℕ → ℂ)
    {y : H} (hy : y ∈ hidden T φ d) : block T (φ.smulRight x) a y (d+1) ∈ hidden T φ d := by
  have he (j : ℕ) (hj : j < d) : φ.smulRight x ((T^j) y) = 0 := by
    have hu := hy 0 j hj
    rw [pow_zero, one_apply_eq_self] at hu
    rw [ContinuousLinearMap.smulRight_apply, hu, zero_smul]
  rw [block, until_last a he d le_rfl, ContinuousLinearMap.smulRight_apply]
  apply (hidden T φ d).add_mem
  · have ht := hidden_power T φ d y hy
    rwa [pow_succ', mul_apply_eq_comp] at ht
  · exact (hidden T φ d).smul_mem _ ((hidden T φ d).smul_mem _ hx)

variable [CompleteSpace H]

theorem same_block (hd : 0 < d) (h : lowerRate (T^(d+1)) ≠ ⊤)
    (hr : Module.rank ℂ (LinearMap.range F.toLinearMap) = 1)
    (hz : ∀ j < d, F*T^j*F = 0) (hp : Quasi (T+F)) :
    ∃ M : Submodule ℂ H, middle M ∧ (∀ y, F y ∈ M) ∧ (∀ y ∈ M, F y = 0) ∧
      stable (T^(d+1)) M ∧ ∀ (a : ℕ → ℂ) (y : H), y ∈ M → block T F a y (d+1) ∈ M := by
  obtain ⟨x,φ,hx,hf,rfl⟩ := rank_one_representation hr
  have ht := quasi_of_pow (lowerRate.finite_quasi h)
  have he := (normal h (fun j hj => (vanish_iff hx hf T j).mp (hz j hj)) hp).1
  have hm : x ∈ hidden T φ d := by
    intro k j hj
    have hu := early_zero (f := fun z => 1-exp (-φ ((T^d) x)*z)) ht he hj k
    rw [← mul_apply_eq_comp, ← pow_mul, ← pow_add, add_comm, pow_add, mul_apply_eq_comp, pow_mul] at hu
    exact hu
  have ha (y : H) (hy : y ∈ hidden T φ d) : φ y = 0 := by
    have hu := hy 0 0 hd
    rwa [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self] at hu
  refine ⟨hidden T φ d, ⟨(hidden T φ d).ne_bot_iff.mpr ⟨x,hm,hx⟩, ?_,
    hidden_closed T φ d⟩, fun y => (hidden T φ d).smul_mem _ hm,
    fun y hy => by rw [ContinuousLinearMap.smulRight_apply, ha y hy, zero_smul],
    hidden_power _ _ _, fun a _ hy => hidden_block hm a hy⟩
  intro hu
  apply hf
  ext1 y
  exact ha y (by rw [hu]; exact Submodule.mem_top)

end MathLab.Delay
