import Questions

/-!
The small cases use only the kernel evaluator. The two recurrences
let it use its built-in reduction rules on ordinary natural numbers.
-/
namespace LCM
open Finset Questions

def running : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (n+1) (running n)

theorem running_eq (n : ℕ) : running n = Nat.lcmUpto n := by
  induction n with
  | zero => simp [running, Nat.lcmUpto]
  | succ n ih =>
    rw [running, ih]
    have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_insert, mem_Icc]
      omega
    unfold Nat.lcmUpto
    rw [h, lcm_insert]
    rfl

def block (n : ℕ) : ℕ → ℕ
  | 0 => running (n^3/n)
  | k+1 => block n k * running (n^3/(n+k+1))

theorem block_eq (n k : ℕ) :
    block n k = ∏ j ∈ Icc n (n+k), Nat.lcmUpto (n^3/j) := by
  induction k with
  | zero => simp [block, running_eq]
  | succ k ih =>
    rw [block, ih, running_eq, ← Nat.add_assoc, prod_Icc_succ_top (by omega)]

theorem product_eq (n : ℕ) : product n = block n n := by
  rw [block_eq, product, two_mul]

theorem cutoff : Cutoff := by
  intro n hn hn'
  rw [product_eq]
  interval_cases n <;> decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem small (n : ℕ) (hn : 4 ≤ n) (hu : n < 64) : Greater n := by
  unfold Greater
  rw [product_eq]
  interval_cases n <;> decide +kernel

end LCM

