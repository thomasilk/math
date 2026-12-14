module

public import MathLab.TwinRelation
public import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- The two fields as extensions of their common base. -/
abbrev E (K : IntermediateField ℚ ℂ) := IntermediateField.extendScalars (le_up K)
abbrev Lg (K : IntermediateField ℚ ℂ) := IntermediateField.extendScalars (le_down K)

/-- Linear disjointness over any relatively algebraically closed rigid
base. At the algebraic base this is the conclusion of Cheng et al.,
J. Number Theory 129 (2009), Theorem 1. -/
theorem disjoint (r : Rigid M K) (hd : Discrepancy) (hk : Full K) :
    (E K).LinearDisjoint (Lg K) := by
  apply IntermediateField.LinearDisjoint.symm
  let b := Basis.ofVectorSpace K (Lg K)
  apply IntermediateField.LinearDisjoint.of_basis_left b
  change LinearIndependent (up K) ((Lg K).val ∘ b)
  apply keep_linear r hd hk (fun i => (b i).property)
  exact b.linearIndependent.map' (Lg K).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr (Lg K).val.injective)

theorem intersection (r : Rigid M K) (hd : Discrepancy) (hk : Full K) :
    up K ⊓ down K = K := by
  apply le_antisymm _ (le_inf (le_up K) (le_down K))
  intro a ha
  by_contra h
  obtain ⟨d,he,_,hh⟩ := move_up r hd hk ha.1 h
  exact zero_ne_one ((he _ ha.2).symm.trans hh)

/-- The special case with the full field of algebraic numbers. -/
theorem cheng (hd : Discrepancy) : (E Numbers).LinearDisjoint (Lg Numbers) :=
  disjoint numbers_rigid hd numbers_full

end MathLab.Towers

