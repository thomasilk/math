module

public import MathLab.DepthStairs

@[expose] public section

noncomputable section
namespace MathLab.ElPaths
open Module Complex ExpCycle ClosedTuples



variable {i j k n : ℕ} {z : ℕ → ℂ}

/-- Consecutive values are linked by nonconstant algebraic correspondences
between exp of the first and the second. -/
def Walk (z : ℕ → ℂ) (i j : ℕ) : Prop := ∀ k, i ≤ k → k < j → Edge (z k) (z (k+1))

theorem Walk.step (e : Walk z i j) (h : i ≤ k) (h' : k < j)
    (hx : z k ∈ rounds n) : z (k+1) ∈ rounds (n+1) :=
  ((rounds_full _).follow (e k h h')).mp (upper n (exp_stage (N := (rounds n).toSubmodule) hx))

theorem Walk.travel (e : Walk z i j) (hi : z i ∈ rounds n)
    (ik : i ≤ k) (kj : k ≤ j) : z k ∈ rounds (n+(k-i)) := by
  induction k,ik using Nat.le_induction with
  | base => simpa
  | succ k h ih =>
    rw [show n+(k+1-i)=n+(k-i)+1 by omega]
    exact e.step h kj (ih (by omega))

theorem Walk.bound (e : Walk z i j) (hi : z i ∈ stair n) :
    ∀ k, i ≤ k → k ≤ j → z k ∈ stair (2*(n+j)) := by
  have hh : z i ∈ rounds n := by
    rw [← even_stair]
    exact stair_mono (by omega : n ≤ 2*n) hi
  intro k ik kj
  rw [even_stair]
  exact rounds_mono (show n+(k-i) ≤ n+j by omega) (e.travel hh ik kj)

variable (hd : Discrepancy)
include hd

/-- Two visits to one field force the entire intervening segment into it.
Strip off unnecessary steps, using one of the endpoints for the last term. -/
theorem Walk.between (e : Walk z i j) (hi : z i ∈ stair n) (hj : z j ∈ stair n) :
    ∀ k, i ≤ k → k ≤ j → z k ∈ stair n := by
  suffices hh : ∀ b : ℕ, (∀ l, i ≤ l → l ≤ j → z l ∈ stair b) →
      ∀ k, i ≤ k → k ≤ j → z k ∈ stair n from hh _ (e.bound hi)
  intro b
  induction b with
  | zero => exact fun h k ik kj => stair_mono (Nat.zero_le n) (h _ ik kj)
  | succ b ih =>
    intro h
    by_cases hn : b+1 ≤ n
    · exact fun k ik kj => stair_mono hn (h _ ik kj)
    apply ih
    intro k ik kj
    rcases descent hd b with hs|ht
    · rcases kj.eq_or_lt with rfl|hkj
      · exact stair_mono (by omega : n ≤ b) hj
      · exact hs _ _ (e k ik hkj) (h _ ik kj) (h _ (by omega) hkj)
    · rcases ik.eq_or_lt with rfl|hik
      · exact stair_mono (by omega : n ≤ b) hi
      · have he := e (k-1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
        exact ht _ _ he (h _ (by omega) (by omega)) (h _ ik kj)

/-- There is at most one algebraic entry on the path. -/
theorem Walk.one_algebraic (e : Walk z i j) (h : i < j)
    (hi : z i ∈ Numbers) (hj : z j ∈ Numbers) : False :=
  bottom hd (e i le_rfl h) hi (e.between hd (n := 0) hi hj _ (by omega) h)

/-- Two distinct positions cannot both first enter at the same step. -/
theorem Walk.separate (e : Walk z i j) (h : i < j)
    (hi : z i ∈ stair (n+1)) (hj : z j ∈ stair (n+1)) :
    z i ∈ stair n ∨ z j ∈ stair n := by
  have hh := e.between hd hi hj
  rcases descent hd n with hs|ht
  · exact Or.inl (hs _ _ (e i le_rfl h) hi (hh _ (by omega) h))
  · have he := e (j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at he
    exact Or.inr (ht _ _ he (hh _ (by omega) (by omega)) hj)

end MathLab.ElPaths

