module

public import MathLab.RecoverLimit

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

namespace Motion

variable (A : Motion K I) {r : I → ℤ} {d e : ℤ} {y : K}

/-- Missing free coefficients relative to k unrestricted coordinates.
With coordinate shifts the height may be negative. -/
def deficit (r : I → ℤ) (d : ℤ) : ℤ :=
  (A.rank:ℤ) * (d+1) - finrank K (A.parts r d)

/-- The eventual deficit of the polynomial sections. -/
def height (r : I → ℤ) := A.deficit r (A.full r 0).choose

theorem next_deficit (r : I → ℤ) (d : ℤ) (y : K) :
    A.deficit r (d+1) + finrank K (A.probe r (d+1) y) =
      A.deficit r d + A.rank := by
  have hg := A.growth r (d+1) y
  rw [add_sub_cancel_right] at hg
  unfold deficit
  rw [mul_add _ (d+1) 1, mul_one]
  omega

theorem increasing (r : I → ℤ) : Monotone (A.deficit r) := by
  apply monotone_int_of_le_succ
  intro d
  have hl := Submodule.finrank_mono (A.probe_le (r := r) (y := 0) (d := d+1))
  rw [A.rank_eq] at hl
  have := A.next_deficit r d 0
  omega

omit [Fintype I] in
theorem stays (h : A.probe r d y = A.plane y) (le : d ≤ e) : A.probe r e y = A.plane y :=
  le_antisymm A.probe_le (h.ge.trans (A.larger le))

theorem stops (h : A.probe r d y = A.plane y) (he : d ≤ e) : A.deficit r e = A.deficit r d := by
  suffices ∀ n : ℕ, A.deficit r (d+n) = A.deficit r d by
    rw [show e = d + (↑(e-d).toNat : ℤ) by omega]
    exact this _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := A.next_deficit r (d+n) y
    rw [A.stays h (by omega), A.rank_eq] at hstep
    rw [Nat.cast_succ,← add_assoc,← ih]
    exact add_right_cancel hstep

theorem at_height (h : A.probe r d y = A.plane y) : A.height r = A.deficit r d := by
  unfold height
  rcases le_total d (A.full r 0).choose with hl|hl
  · exact A.stops h hl
  exact (A.stops (A.full r 0).choose_spec hl).symm

theorem lower (r : I → ℤ) (d : ℤ) : A.deficit r d ≤ A.height r := by
  unfold height
  rcases le_total d (A.full r 0).choose with hl|hl
  · exact A.increasing r hl
  exact (A.stops (A.full r 0).choose_spec hl).le

/-- One-sided errors count only model directions missing in a report. -/
def errors (s : Finset K) (W : Reports K I) : ℕ := ∑ a ∈ s, missing (A.plane a) (W a)

def price (s : Finset K) (W : Reports K I) (r : I → ℤ) := A.height r + A.errors s W

end Motion

end MathLab.Recovery

