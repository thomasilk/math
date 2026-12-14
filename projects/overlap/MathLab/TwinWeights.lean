module

public import MathLab.TwinIdentity

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


namespace Branch

def key : Option Branch → ℂ
  | none => 0
  | some p => p.value

theorem in_up_key : ∀ i, key i ∈ up Numbers
  | none => zero_mem _
  | some p => p.in_up

theorem key_injective (hd : Discrepancy) : Function.Injective key := by
  rintro (_|p) (_|q) h
  · rfl
  · exact False.elim (nonzero hd q h.symm)
  · exact False.elim (nonzero hd p h)
  · exact congrArg some (injective hd h)

def decode : Weight →ₗ[Numbers] ℂ := Finsupp.linearCombination Numbers (exp ∘ key)

theorem decode_injective (hd : Discrepancy) : Function.Injective decode :=
  linear_exp hd in_up_key (key_injective hd)

theorem decoded_mem (w : Weight) : decode w ∈ up Numbers := by
  rw [decode,Finsupp.linearCombination_apply,Finsupp.sum]
  apply sum_mem
  intro i _
  exact (up Numbers).mul_mem (le_up _ (w i).property) (up_closed (in_up_key i))

theorem decoded (p : Branch) : decode p.weight = p.value := by
  cases p with
  | start t =>
    rw [decode,weight,Finsupp.linearCombination_single,Function.comp_apply,key,exp_zero]
    exact mul_one _
  | step p a b =>
    rw [decode,weight,map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      Function.comp_apply,Function.comp_apply,key,key,exp_zero]
    change _ + (b : ℂ) * 1 = _
    rw [mul_one]
    rfl

/-- Rational rank over a formal space gives the exact input rank. -/
theorem directions_test (hd : Discrepancy) (p : I → Branch) :
    LinearIndependent ℚ (value ∘ p) ↔ LinearIndependent ℚ (weight ∘ p) := by
  let f := decode.restrictScalars ℚ
  have he : value ∘ p = f ∘ (weight ∘ p) :=
    funext fun i => (decoded (p i)).symm
  rw [he]
  exact ⟨LinearIndependent.of_comp f,fun h =>
    h.map' f (LinearMap.ker_eq_bot.mpr (decode_injective hd))⟩

end Branch

end MathLab.Towers

