module

public import MathLab.TwinSpectral

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- Relative Lindemann–Weierstrass. The exponents may be arbitrarily
high in the exponential tower and the linear coefficients arbitrarily
deep in the logarithmic one. -/
theorem distinct_over_logs (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (hu : ∀ i, u i ∈ up K) (hin : ∀ i j, u i - u j ∈ M → i = j) :
    LinearIndependent (down K) (exp ∘ u) := by
  have rd := down_rigid r hk
  exact distinct_exp rd hd (fun i => up_mono (le_down K) (hu i))
    (fun i j h => hin i j ((crossing r hd hk _).mp
      ⟨(up K).sub_mem (hu i) (hu j),rd.outputs _ h⟩))

/-- In the absolute case equality is the only collision. -/
theorem all_exponentials (hd : Discrepancy) :
    LinearIndependent (down Numbers) (fun z : up Numbers => exp (z : ℂ)) :=
  distinct_over_logs numbers_rigid hd numbers_full (u := fun z : up Numbers => (z : ℂ))
    (fun i => i.property) (fun _ _ h => Subtype.ext (sub_eq_zero.mp h))

theorem linear_exp (hd : Discrepancy) (hu : ∀ i, u i ∈ up Numbers) (hi : Function.Injective u) :
    LinearIndependent Numbers (exp ∘ u) :=
  distinct_exp numbers_rigid hd hu (fun _ _ h => hi (sub_eq_zero.mp h))

/-- Two differently labeled exponentials from the upward tower cannot
be related by a scalar from the downward tower. -/
theorem quotient_test (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (hx : x ∈ up K) (hy : y ∈ up K) :
    exp x / exp y ∈ down K ↔ x-y ∈ M := by
  rw [← exp_sub,← crossing r hd hk]
  exact ⟨fun h => ⟨(up K).sub_mem hx hy,h⟩,And.right⟩

end MathLab.Towers

