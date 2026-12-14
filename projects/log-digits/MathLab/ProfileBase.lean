module

public import MathLab.CodeSharp

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- The earliest stage admitting a value. Even stages include both operations
of the last full round, odd stages only its exponentials. -/
structure At (x : ℂ) (n : ℕ) : Prop where
  mem : x ∈ stair n
  min : ∀ {k : ℕ}, x ∈ stair k → n ≤ k

theorem At.exists_of (h : x ∈ Liouvillian) : ∃ n, At x n := by
  classical
  have he : ∃ n, x ∈ stair n := by
    obtain ⟨k,hk⟩ := some_round.mp h
    exact ⟨2*k,by rwa [even_stair]⟩
  exact ⟨Nat.find he, Nat.find_spec he,fun {_} h' => Nat.find_min' he h'⟩

theorem At.unique (hx : At x n) (hy : At x k) : n = k :=
  le_antisymm (hx.min hy.mem) (hy.min hx.mem)

theorem At.earlier (h : At x n) (hk : k < n) : x ∉ stair k :=
  fun hv => not_lt.mpr (h.min hv) hk

theorem At.le (h : At x n) (hk : n ≤ k) : x ∈ stair k := stair_mono hk h.mem

theorem At.eqv (h : At x n) (e : ∀ k, x ∈ stair k ↔ y ∈ stair k) : At y n :=
  ⟨(e n).mp h.mem,fun {k} hh => h.min ((e k).mpr hh)⟩

theorem At.next (hx : x ∈ stair n) (hp : ∀ k, n = k+1 → x ∉ stair k) : At x n := by
  refine ⟨hx,fun {k} hk => ?_⟩
  by_contra! h
  exact hp (n-1) (by omega) (stair_mono (by omega : k ≤ n-1) hk)

theorem At.even (h : At x (2*i)) : x ∈ rounds i := by
  rw [← even_stair]
  exact h.mem

theorem At.odd (h : At x (2*i+1)) : x ∈ half i := by
  rw [← odd_stair]
  exact h.mem

theorem At.avoids (h : At x (2*i+1)) : x ∉ rounds i := by
  rw [← even_stair]
  exact h.earlier (by omega)

theorem At.avoids_half (h : At x (2*(i+1))) : x ∉ half i := by
  rw [← odd_stair]
  exact h.earlier (by omega)

theorem at_odd (h : x ∈ half i) (h' : x ∉ rounds i) : At x (2*i+1) := by
  apply At.next (by rwa [odd_stair])
  rintro k hk
  rwa [show k=2*i by omega,even_stair]

theorem at_even (h : x ∈ rounds (i+1)) (h' : x ∉ half i) : At x (2*(i+1)) := by
  apply At.next (by rwa [even_stair])
  rintro k hk
  rwa [show k=2*i+1 by omega,odd_stair]

theorem start (h : x ∈ Numbers) : At x 0 := ⟨h,fun _ => Nat.zero_le _⟩

end MathLab.ElPaths.Levels

