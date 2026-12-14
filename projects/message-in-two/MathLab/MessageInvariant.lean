module

public import MathLab.MessageTile

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


variable {B i j : ℕ} {L k : ℕ → ℕ}

theorem Tests.at_pair (h : Tests m B L k) (hi : i < m) (hj : j < m) :
    0 < L i ∧ L i ≤ q 2000 ∧ q 2000 ≤ L i + P*m ∧
    i + m*k i ≤ B ∧ L i + P*m < K ∧
    L j + P*(i+2) ≤ expLo (L i) ∧
    expHi (L i + P*m) ≤ L j + P*(i+m*k i+m+2) := h ⟨i,hi⟩ ⟨j,hj⟩

def InBand (m : ℕ) (L : ℕ → ℕ) (i : ℕ) (s : ℝ) : Prop :=
  grid (L i) ≤ s ∧ s ≤ grid (L i) + m

theorem Tests.start (h : Tests m B L k) (hi : i < m) : InBand m L i 2 := by
  obtain ⟨_,hl,hh,_⟩ := h.at_pair hi hi
  have h1 := grid_le.mpr hl
  have h2 := grid_le.mpr hh
  rw [two_point] at h1 h2
  rw [grid_add,grid_mul] at h2
  exact ⟨h1,h2⟩

theorem Tests.step (h : Tests m B L k) (hi : i < m) (hj : j < m) (hs : InBand m L i s) :
    InBand m L j (Real.exp s - (give m i (k i) s (grid (L j)) + 2:ℝ)) := by
  obtain ⟨_,_,_,_,hk,hl,hh⟩ := h.at_pair hi hj
  have h1 := (grid_le.mpr hl).trans (expLo_ok _)
  have h2 := (expHi_ok _ hk).trans (grid_le.mpr hh)
  rw [grid_add,grid_mul] at h1
  rw [grid_add,grid_mul,grid_add,grid_mul] at h2
  push_cast at h1 h2
  exact give_result (Nat.zero_lt_of_lt hi)
    (h1.trans (Real.exp_le_exp.mpr hs.1)) ((Real.exp_le_exp.mpr hs.2).trans h2)

def cursor (m : ℕ) (L k a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 2
  | n+1 =>
    let s := cursor m L k a n
    Real.exp s - (give m (a n) (k (a n)) s (grid (L (a (n+1)))) + 2:ℝ)

def send (m : ℕ) (L k a : ℕ → ℕ) (n : ℕ) :=
  give m (a n) (k (a n)) (cursor m L k a n) (grid (L (a (n+1))))

theorem Tests.safe (h : Tests m B L k) (ha : ∀ n, a n < m) (n : ℕ) :
    InBand m L (a n) (cursor m L k a n) := by
  induction n with
  | zero => exact h.start (ha 0)
  | succ n ih => exact h.step (ha n) (ha (n+1)) ih

end MathLab.LogCode.Residue

