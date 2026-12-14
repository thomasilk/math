module

public import MathLab.RecoverAnswers

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {J : Type} [Fintype J]

/-- Columns indexed by I, output channels indexed by J. -/
abbrev Machine (F I J : Type) [Field F] := J → I → F[X]

/-- Relative to a constant input allow h extra degrees of motion on the output. -/
def bias (I J : Type) (h : ℕ) : I ⊕ J → ℤ
  | .inl _ => 0
  | .inr _ => h

def col (M : Machine K I J) (i : I) : Curve K (I ⊕ J)
  | .inl k => if i = k then 1 else 0
  | .inr j => M j i

def checkRow (M : Machine K I J) (j : J) : Curve K (I ⊕ J)
  | .inl i => - M j i
  | .inr k => if j = k then 1 else 0

def graph (M : Machine K I J) (y : K) : Space K (I ⊕ J) where
  carrier := {x | ∀ j, x (.inr j) = ∑ i, (M j i).eval y * x (.inl i)}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro x z hx hz j
    rw [Pi.add_apply, hx j, hz j, ← sum_add_distrib]
    simp [mul_add]
  smul_mem' := by
    intro c x hx j
    rw [Pi.smul_apply, hx j, Finset.smul_sum]
    simp only [smul_eq_mul, Pi.smul_apply,mul_left_comm c]

variable {M : Machine K I J} {y : K} {x : I ⊕ J → K}

omit [Fintype J] in
theorem in_graph :
    x ∈ graph M y ↔ ∀ j, x (.inr j) = ∑ i, (M j i).eval y * x (.inl i) := Iff.rfl

omit [Fintype J] in
theorem by_columns (hx : x ∈ graph M y) :
    x = ∑ i, x (.inl i) • atPoint y (col M i) := by
  funext u
  rcases u with i|j
  · simp [sum_apply, col,apply_ite]
  · simp [sum_apply,col,in_graph.mp hx j, mul_comm]

theorem by_rows (W : Space K (I ⊕ J)) :
    W ≤ graph M y ↔ ∀ j, atPoint y (checkRow M j) ∈ perp W := by
  have e (j : J) (v : I ⊕ J → K) :
      (∑ a, atPoint y (checkRow M j) a * v a) =
      v (.inr j) - ∑ i, (M j i).eval y * v (.inl i) := by
    rw [Fintype.sum_sum_type]
    simp [checkRow,apply_ite,ite_mul,sub_eq_add_neg, add_comm]
  simp_rw [mem_perp,e,sub_eq_zero]
  exact ⟨fun h j v hv => h hv j,fun h v hv j => h j v hv⟩

omit [Fintype I] [Fintype J] in
theorem cols_cost {h : ℕ} (hm : ∀ j i, within (M j i) h)
    (i : I) (a : I ⊕ J) : within (col M i a) (bias I J h a) := by
  cases a with
  | inl k => simp [col,bias,within]; split <;> simp
  | inr j => exact hm j i

omit [Fintype I] [Fintype J] in
theorem rows_cost {h : ℕ} (hm : ∀ j i, within (M j i) h)
    (j : J) (a : I ⊕ J) : within (checkRow M j a) ((h:ℤ) + (-bias I J h) a) := by
  cases a with
  | inl i => simpa [checkRow,bias,within] using hm j i
  | inr k => simp [checkRow,bias,within]; split <;> simp

end MathLab.Recovery

