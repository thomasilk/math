module

public import MathLab.RecoverAxes

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

namespace Five

def sites : Finset ℚ := {1,2,3,4,5}
def target : Finset (Fin 6) := {0,1,2}

def keep (x : ℚ) : Finset (Fin 6) :=
  if x = 1 then {1,2,3}
  else if x = 2 then {0,2,4}
  else if x = 3 then {0,1,5}
  else if x = 4 then {1,2,4}
  else {0,2,5}

def input := axisData ℚ keep
def answer := axes ℚ target

theorem reports : (∀ a ∈ sites, input a ≠ answer ∧ finrank ℚ (input a) = 3) ∧
    finrank ℚ answer = 3 := by
  constructor
  · intro a ha
    have he : keep a ≠ target ∧ (keep a).card = 3 := by
      simp only [sites, mem_insert, mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> decide
    exact ⟨fun h => he.1 (axes_inj ℚ h),(axes_rank ℚ _).trans he.2⟩
  · rw [answer,axes_rank]
    decide

theorem result (y : ℚ) : fiber sites input 0 y 2 = answer := by
  unfold input answer
  rw [diagonal]
  apply congrArg (axes ℚ)
  ext i
  rw [mem_filter, and_iff_right (mem_univ _),Pi.zero_apply,add_zero]
  have he : misses sites keep i = sites.filter (fun a => i ∉ keep a) := by
    ext; simp [misses]
  rw [he]
  clear he
  revert i
  decide

theorem exercise :
    (∀ a ∈ sites, input a ≠ answer ∧ finrank ℚ (input a) = 3) ∧
    finrank ℚ answer = 3 ∧ (∀ y, fiber sites input 0 y 2 = answer) ∧
    ∀ y V, explains sites input 0 y V → finrank ℚ V = 3 → V = answer := by
  refine ⟨reports.1,reports.2,result,?_⟩
  intro y V hv hr
  have hh := decode hv (d := 2) (by rw [result,reports.2,hr])
  exact hh.symm.trans (result y)

end Five

end MathLab.Recovery

