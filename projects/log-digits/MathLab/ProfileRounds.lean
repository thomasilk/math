module

public import MathLab.ProfileClassification

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- Whole-round complexity. A round takes all exponentials and logarithms
of elements present at the start of the round and then closes algebraically. -/
structure Cost (x : ℂ) (d : ℕ) : Prop where
  mem : x ∈ rounds d
  min : ∀ {k : ℕ}, x ∈ rounds k → d ≤ k

theorem Cost.unique (h : Cost x n) (h' : Cost x i) : n = i :=
  le_antisymm (h.min h'.mem) (h'.min h.mem)

theorem Cost.le_iff (h : Cost x n) : n ≤ i ↔ x ∈ rounds i :=
  ⟨fun hi => rounds_mono hi h.mem,fun hu => h.min hu⟩

theorem Cost.alg (h : Cost x n) : n = 0 ↔ x ∈ Numbers := by
  rw [← Nat.le_zero]
  exact h.le_iff

def whole (a : ℕ → ℕ) (n : ℕ) := (a n+1)/2

theorem At.cost (h : At x n) : Cost x ((n+1)/2) := by
  constructor
  · rw [← even_stair]
    exact h.le (by omega)
  · intro k hk
    rw [← even_stair] at hk
    have := h.min hk
    omega

/-- All profiles are determined by their values d at zero and b at d. -/
def curve (d b : ℕ) (k : ℕ) : ℕ := max (d-k) (k+b-d)

variable {b d : ℕ}

theorem curve_start (hb : b ≤ 2*d) : curve d b 0 = d := by
  unfold curve
  omega

theorem curve_read (d b : ℕ) : curve d b d = b := by
  unfold curve
  omega

theorem same_curve {d' b' : ℕ} (hb : b ≤ 2*d) (hb' : b' ≤ 2*d') (he : curve d b = curve d' b') :
    d = d' ∧ b = b' := by
  have hd : d = d' := by rw [← curve_start hb,he,curve_start hb']
  subst d'
  exact ⟨rfl,by rw [← curve_read d b,he,curve_read]⟩

theorem curve_zero : curve d b n = 0 ↔ n = d ∧ b = 0 := by
  unfold curve
  omega

theorem curve_last (hb : b ≤ 2*d) : curve d b n ≤ d ↔ n ≤ 2*d-b := by
  unfold curve
  omega

end MathLab.ElPaths.Levels

