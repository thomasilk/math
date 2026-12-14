module

public import MathLab.MessageDelay

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- Index of the tile containing y. At the very last endpoint choose the
last tile. This matters because all intervals are closed. -/
def tile (m k : ℕ) (y : ℝ) := min k ⌊y/m⌋₊

theorem tile_range {k : ℕ} (hm : 0 < m) (hs : 0 ≤ s) (he : s ≤ (k+1:ℝ)*m) :
    (tile m k s:ℝ)*m ≤ s ∧ s ≤ ((tile m k s:ℝ)+1)*m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h : (⌊s/m⌋₊:ℝ)*m ≤ s :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hs hp.le))
  constructor
  · apply le_trans _ h
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right k _)) hp.le
  · rw [tile]
    rcases le_total k ⌊s/m⌋₊ with hi|hi
    · rwa [min_eq_left hi]
    · rw [min_eq_right hi]
      exact ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)).le

def give (m a k : ℕ) (s v : ℝ) := a + m * tile m k (Real.exp s - 2 - v - a)

theorem give_mod {a : ℕ} (ha : a < m) (k : ℕ) (s v : ℝ) :
    give m a k s v % m = a := by
  rw [give,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem give_cap (m a k : ℕ) (s v : ℝ) : give m a k s v ≤ a+m*k :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left _ _)) _

theorem give_result {a k : ℕ} {v : ℝ} (hm : 0 < m)
    (hl : v + (a+2:ℝ) ≤ Real.exp s)
    (hh : Real.exp s ≤ v + (a+m*k+m+2:ℝ)) :
    v ≤ Real.exp s - (give m a k s v + 2:ℝ) ∧
    Real.exp s - (give m a k s v + 2:ℝ) ≤ v + m := by
  obtain ⟨h1,h2⟩ := tile_range (s := Real.exp s - 2 - v - a)
    (k:=k) hm (by linarith) (by linarith)
  unfold give
  push_cast
  constructor <;> linarith

/-- Sufficient interval certificate for a delay of one.
L a is the left endpoint on the grid and k a counts full steps of m. -/
def Tests (m B : ℕ) (L k : ℕ → ℕ) :=
  ∀ a c : Fin m,
    0 < L a ∧ L a ≤ q 2000 ∧ q 2000 ≤ L a + P*m ∧
    a.val + m*k a ≤ B ∧ L a + P*m < K ∧
    L c + P*(a.val+2) ≤ expLo (L a) ∧
    expHi (L a + P*m) ≤ L c + P*(a.val+m*k a+m+2)

end MathLab.LogCode.Residue

