import MathLab.DelayBlocks

/-! Arbitrary blocks concatenate. Choosing one nonzero setting and subtracting the all-zero run isolates a single rank-one term. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T F : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {M : Submodule ℂ H} {r : ℕ}

def preserves (T F : H →L[ℂ] H) (r : ℕ) (M : Submodule ℂ H) : Prop :=
  ∀ (a : ℕ → ℂ) (y : H), y ∈ M → block T F a y r ∈ M

theorem block_add (T F : H →L[ℂ] H) (a : ℕ → ℂ) (y : H) (r s : ℕ) :
    block T F a y (r+s) = block T F (fun i => a (r+i)) (block T F a y r) s := by
  induction s with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, block, ih]
    conv_rhs => rw [block]

theorem preserves.multiple (h : preserves T F r M) {s : ℕ} (hs : r ∣ s) :
    preserves T F s M := by
  obtain ⟨k,rfl⟩ := hs
  induction k with
  | zero =>
    intro a y hy
    rwa [Nat.mul_zero, block]
  | succ k ih =>
    intro a y hy
    rw [Nat.mul_succ, block_add]
    exact h _ _ (ih _ _ hy)

theorem block_zero (T F : H →L[ℂ] H) (y : H) (n : ℕ) :
    block T F 0 y n = (T^n) y := by
  induction n with
  | zero => rw [block, pow_zero, one_apply_eq_self]
  | succ k ih => rw [block, ih, Pi.zero_apply, zero_smul, add_zero, pow_succ', mul_apply_eq_comp]

def impulse (k n : ℕ) : ℂ := if n = k then 1 else 0

theorem before (T F : H →L[ℂ] H) (y : H) (k n : ℕ) (hn : n ≤ k) :
    block T F (impulse k) y n = (T^n) y := by
  induction n with
  | zero => rw [block, pow_zero, one_apply_eq_self]
  | succ l ih =>
    have he : impulse k l = 0 := ite_eq_right (by omega)
    rw [block, ih (by omega), he, zero_smul, add_zero, pow_succ', mul_apply_eq_comp]

theorem after (T F : H →L[ℂ] H) (y : H) (k j : ℕ) :
    block T F (impulse k) y (k+1+j) =
      (T^(k+1+j)) y + (T^j) (F ((T^k) y)) := by
  induction j with
  | zero =>
    have he : impulse k k = 1 := ite_eq_left rfl
    rw [Nat.add_zero, block, before T F y k k le_rfl, he, one_smul,
      pow_succ', mul_apply_eq_comp, pow_zero, one_apply_eq_self]
  | succ j ih =>
    have he : impulse k (k+1+j) = 0 := ite_eq_right (by omega)
    rw [← Nat.add_assoc, block, ih, he, zero_smul, add_zero, map_add, pow_succ',
      mul_apply_eq_comp, pow_succ' T j, mul_apply_eq_comp]

theorem preserves.pulse (h : preserves T (φ.smulRight x) r M) {y : H} (hy : y ∈ M)
    {k j : ℕ} (hk : φ ((T^k) y) ≠ 0) (hd : r ∣ k+j+1) : (T^j) x ∈ M := by
  rw [add_right_comm] at hd
  have hu := h.multiple hd
  have he := hu (impulse k) y hy
  have hz := hu 0 y hy
  rw [after, ContinuousLinearMap.smulRight_apply, map_smul] at he
  rw [block_zero] at hz
  exact (M.smul_mem_iff hk).mp ((M.add_mem_iff_right hz).mp he)

end MathLab.Delay
