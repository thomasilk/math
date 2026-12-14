module

public import MathLab.MessageUniversal

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-! Integer interval arithmetic whose certificates reduce in the kernel.
The first two operations round repeated squares outward at scale s. -/

def sqL (z s : ℕ) : ℕ → ℕ
  | 0 => z
  | n+1 => let u := sqL z s n; u*u/s

def sqH (z s : ℕ) : ℕ → ℕ
  | 0 => z
  | n+1 => let u := sqH z s n; u*u/s+1

theorem div_low (a b : ℕ) : ((a/b:ℕ):ℝ) * (b:ℝ) ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

theorem div_high (a b : ℕ) (hb : 0 < b) :
    (a:ℝ) ≤ (((a/b+1:ℕ):ℝ)) * (b:ℝ) := by
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem sqL_ok {z S : ℕ} (hs : 0 < S) (hz : (z:ℝ) ≤ S*Real.exp t) (n : ℕ) :
    (sqL z S n:ℝ) ≤ S * Real.exp (2^n*t) := by
  induction n with
  | zero => simpa [sqL] using hz
  | succ n ih =>
    rw [sqL,pow_succ',mul_assoc,two_mul,Real.exp_add]
    let u := sqL z S n
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < S by positivity)
    apply (div_low (u*u) S).trans
    rw [Nat.cast_mul]
    have h := mul_self_le_mul_self (Nat.cast_nonneg (α:=ℝ) u) ih
    exact h.trans_eq (by ring)

theorem sqH_ok {z S : ℕ} (hs : 0 < S) (hz : S*Real.exp t ≤ (z:ℝ)) (n : ℕ) :
    S * Real.exp (2^n*t) ≤ (sqH z S n:ℝ) := by
  induction n with
  | zero => simpa [sqH] using hz
  | succ n ih =>
    rw [sqH,pow_succ',mul_assoc,two_mul,Real.exp_add]
    let u := sqH z S n
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < S by positivity)
    apply le_trans _ (div_high (u*u) S hs)
    rw [Nat.cast_mul]
    have h := mul_self_le_mul_self (by positivity) ih
    exact le_trans (le_of_eq (by ring)) h

end MathLab.LogCode.Residue

