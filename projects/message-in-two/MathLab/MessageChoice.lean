module

public import MathLab.MessageOrder

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- A positive discrepancy in the tails can be spent in multiples of m. -/
def baseQ (m : ℕ) (v u : ℝ) :=
  ⌊(Real.exp u - Real.exp v - m) / m⌋₊

def choice (m : ℕ) (v u : ℝ) (bit : Bool) :=
  if bit then baseQ m v u else baseQ m v u - 1

def emit (m k : ℕ) (v u : ℝ) (bit : Bool) :=
  k + m * choice m v u bit

theorem emit_mod {k : ℕ} (hk : k < m) (v u : ℝ) (bit : Bool) :
    emit m k v u bit % m = k := by
  rw [emit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]

theorem floor_lower (hm : 0 < m) (hs : seed ≤ s) (h : s+m ≤ t) :
    2 ≤ baseQ m s t := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hg := gain hs (by linarith)
  rw [baseQ,Nat.le_floor_iff' (by decide : 2 ≠ 0),le_div_iff₀ hp]
  norm_num
  linarith

theorem choice_inj (hm : 0 < m) (hs : seed ≤ s) (h : s+m ≤ t) (k : ℕ) :
    Injective (emit m k s t) := by
  have hl := floor_lower hm hs h
  intro u v eq
  have he := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (show
      k+m*choice m s t u = k+m*choice m s t v from eq))
  cases u <;> cases v <;> simp [choice] at he ⊢ <;> omega

/-- For either choice the new gap belongs to [m,3m). -/
theorem inside (hm : 0 < m) (hs : seed ≤ s) (h : s+m ≤ t) (bit : Bool) :
    (m:ℝ) ≤ Real.exp t - Real.exp s - (m*choice m s t bit : ℝ) ∧
      Real.exp t - Real.exp s - (m*choice m s t bit : ℝ) < 3*m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hg := gain hs (by linarith)
  have ha : 0 ≤ (Real.exp t - Real.exp s - m)/m := div_nonneg (by linarith) hp.le
  have hh : (baseQ m s t : ℝ) ≤ (Real.exp t - Real.exp s - m)/m := Nat.floor_le ha
  have hu : (Real.exp t - Real.exp s - m)/m < (baseQ m s t : ℝ)+1 := Nat.lt_floor_add_one _
  have h1 : (choice m s t bit : ℝ) ≤ baseQ m s t := by
    norm_cast
    cases bit <;> simp [choice]
  have h2 : (baseQ m s t : ℝ) ≤ choice m s t bit + (1:ℝ) := by
    norm_cast
    cases bit <;> simp [choice]
    omega
  rw [le_div_iff₀ hp] at hh
  rw [div_lt_iff₀ hp] at hu
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 hp.le,
    mul_le_mul_of_nonneg_left h2 hp.le]

end MathLab.LogCode.Residue

