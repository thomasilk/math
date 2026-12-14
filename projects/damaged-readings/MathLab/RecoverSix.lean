module

public import MathLab.RecoverTable

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

namespace Six

def sites : Finset ℚ := {1,2,3,4,5,6}

def glitch (y : ℚ) : Fin 3 :=
  if y = 1 ∨ y = 4 then 0 else if y = 2 ∨ y = 5 then 1 else 2

/-- X times the identity plus a cyclic shift. -/
def device : Machine ℚ (Fin 3) (Fin 3) :=
  fun j i => if i = j then X else if j = i+1 then 1 else 0

def recorded (y : ℚ) : Table ℚ (Fin 3) (Fin 3) :=
  fun j i => (device j i).eval y + if j = glitch y ∧ i = glitch y then 1 else 0

theorem error (y : ℚ) (j i : Fin 3) :
    (device j i).eval y ≠ recorded y j i ↔ j = glitch y ∧ i = glitch y := by
  unfold recorded
  split <;> simp [*]

theorem counts (i : Fin 3) : (sites.filter (fun y => i = glitch y)).card = 2 := by
  revert i
  decide

theorem failed (y : ℚ) : observed recorded y ≠ graph device y :=
  distinct_report ((error y (glitch y) (glitch y)).mpr ⟨rfl,rfl⟩)

theorem degree : ∀ j i, within (device j i) 1 := by
  intro j i
  unfold device
  split
  · simp [within]
  · split <;> simp [within]

theorem cols : columnLimit sites recorded device 2 := by
  simp [columnLimit,error, counts]

theorem rows : rowLimit sites recorded device 2 := by
  simp [rowLimit,error,counts]

theorem size : sites.card = 6 := by decide

/-- The six complete faulty tables determine the full polynomial graph
including the correct values at all six faulty locations. -/
theorem exercise :
    (∀ a ∈ sites, observed recorded a ≠ graph device a ∧
      finrank ℚ (observed recorded a) = 3) ∧
    (∀ y, fiber sites (observed recorded) (bias _ _ 1) y 2 = graph device y) ∧
    ∀ d z, finrank ℚ (fiber sites (observed recorded) (bias _ _ 1) z d) = 3 →
      ∀ y, fiber sites (observed recorded) (bias _ _ 1) y d = graph device y := by
  refine ⟨fun a _ => ⟨failed a,?_⟩,fun y => ?_,fun d z hz y => ?_⟩
  · rw [observed,graph_dim,Fintype.card_fin]
  · exact decode_table degree cols rows le_rfl (by rw [size]; decide) y
  · exact by_rank degree cols rows (by rw [size]; decide) (z := z)
      (by rw [Fintype.card_fin];exact hz) y
end Six

end MathLab.Recovery

