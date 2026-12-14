module

public import MathLab.MessageSmall

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- Grid for states. We keep 80 decimal places during the squarings. -/
def P : ℕ := 10^24
def S : ℕ := 10^80
def K : ℕ := P*2^100
def grid (d : ℕ) : ℝ := d/(P:ℝ)

theorem pp : 0 < P := by decide +kernel
theorem sp : 0 < S := by decide +kernel
theorem kp : 0 < K := by decide +kernel
theorem pr : 0 < (P:ℝ) := by exact_mod_cast pp
theorem sr : 0 < (S:ℝ) := by exact_mod_cast sp

theorem grid_le {u v : ℕ} : grid u ≤ grid v ↔ u ≤ v := by
  rw [grid,grid,div_le_div_iff_of_pos_right pr,Nat.cast_le]

theorem grid_add (u v : ℕ) : grid (u+v) = grid u + grid v := by
  simp [grid,add_div]

theorem grid_mul (v : ℕ) : grid (P*v) = (v:ℝ) := by
  rw [grid,Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ pr.ne']

theorem grid_pos {v : ℕ} (hv : 0 < v) : 0 < grid v := div_pos (by positivity) pr

def expLo (d : ℕ) : ℕ := P * sqL (S*(K+d)/K) S 100 / S
def expHi (d : ℕ) : ℕ := P * sqH (S*K/(K-d)+1) S 100 / S + 1

theorem expLo_ok (d : ℕ) : grid (expLo d) ≤ Real.exp (grid d) := by
  have h := sqL_ok sp (initLo S K d kp) 100
  unfold K at h
  rw [undo] at h
  rw [grid,div_le_iff₀ pr]
  apply le_of_mul_le_mul_right _ sr
  apply (div_low _ _).trans
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left h pr.le)
  try rw [grid]
  exact le_of_eq (by ring)

theorem expHi_ok (d : ℕ) (hd : d < K) : Real.exp (grid d) ≤ grid (expHi d) := by
  have h := sqH_ok sp (initHi S K d hd) 100
  unfold K at h
  rw [undo] at h
  rw [grid,grid,le_div_iff₀ pr]
  apply le_of_mul_le_mul_right _ sr
  apply le_trans _ (div_high _ S sp)
  rw [Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left h pr.le)
  try rw [grid]
  exact le_of_eq (by ring)

set_option maxRecDepth 4096 in
example : expLo (2*P) = 7389056098930650227230427 ∧
    expHi (2*P) = 7389056098930650227230428 := by decide +kernel

end MathLab.LogCode.Residue

