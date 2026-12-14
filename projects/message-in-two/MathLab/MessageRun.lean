module

public import MathLab.MessageChoice

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


def state (m : ℕ) (a : ℕ → ℕ) (x : ℕ → ℝ) (t : ℝ) (c : ℕ → Bool) : ℕ → ℝ
  | 0 => t
  | n+1 =>
    let u := state m a x t c n
    Real.exp u - 2 - emit m (a n) (x n) u (c n)

def code (m : ℕ) (a : ℕ → ℕ) (x : ℕ → ℝ) (t : ℝ) (c : ℕ → Bool) : ℕ → ℕ :=
  fun n => emit m (a n) (x n) (state m a x t c n) (c n)

theorem decodes (ha : ∀ i, a i < m) (x : ℕ → ℝ) (t : ℝ) (c : ℕ → Bool) :
    Carries m a (code m a x t c) := fun i => emit_mod (ha i) _ _ _

variable (hm : 0 < m) (hx : Fits a x) (ht : x 0+m ≤ t)
include hm hx

theorem next {n : ℕ} (c : ℕ → Bool) (h : x n + m ≤ state m a x t c n) :
    x (n+1)+m ≤ state m a x t c (n+1) ∧ state m a x t c (n+1) < x (n+1)+3*m := by
  obtain ⟨h1,h2⟩ := inside hm (hx.min n) h (c n)
  rw [hx.exp n] at h1 h2
  rw [state]
  dsimp only [emit]
  push_cast
  constructor <;> linarith

include ht

theorem maintains (c : ℕ → Bool) (n : ℕ) :
    x n + m ≤ state m a x t c n := by
  induction n with
  | zero => exact ht
  | succ n ih => exact (next hm hx c ih).1

theorem encodes (c : ℕ → Bool) :
    Fits (code m a x t c) (state m a x t c) := by
  obtain ⟨C,hC⟩ := hx.bound
  refine ⟨⟨max t (C+3*m),?_⟩,?_⟩
  · rintro (_|n)
    · exact le_max_left _ _
    · have h := (next hm hx c (maintains hm hx ht c n)).2
      exact h.le.trans ((add_le_add_left (hC (n+1)) _).trans (le_max_right _ _))
  · intro i
    have hn : 0 ≤ state m a x t c (i+1) := by
      linarith [hx.pos (i+1),maintains hm hx ht c (i+1),Nat.cast_nonneg (α := ℝ) m]
    have he : state m a x t c (i+1) + (code m a x t c i + 2 : ℝ) =
        Real.exp (state m a x t c i) := by
      rw [state,code]
      ring
    rw [letter,max_eq_left hn,he,Real.log_exp]

theorem can_tell : Injective (code m a x t) := by
  intro u v eq
  have h := Fits.unique (encodes hm hx ht u)
    (show Fits (code m a x t u) (state m a x t v) by rw [eq]; exact encodes hm hx ht v)
  funext i
  apply choice_inj hm (hx.min i) (maintains hm hx ht v i) (a i)
  have he := congrFun eq i
  simpa only [code,h] using he

end MathLab.LogCode.Residue

