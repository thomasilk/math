module

public import MathLab.TwinWeights

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


namespace Branch

theorem restrict_ai (h : K ≤ L) (hi : AlgebraicIndependent L u) :
    AlgebraicIndependent K u := by
  let _ : Algebra K L := (IntermediateField.inclusion h).toAlgebra
  let _ : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hi.restrictScalars (algebraMap K L).injective

theorem parent_test (hd : Discrepancy) (h0 : Numbers ≤ K) (h1 : K ≤ down Numbers)
    (p : I → Branch) :
    AlgebraicIndependent K (fun i => exp (p i).value) ↔ LinearIndependent ℚ (weight ∘ p) := by
  have hu : ∀ i, (value ∘ p) i ∈ up Numbers := fun i => (p i).in_up
  rw [← directions_test hd,← no_shift]
  refine ⟨fun h => (pure_exp numbers_rigid hd hu).mp (restrict_ai h0 h), fun h => ?_⟩
  exact restrict_ai h1 ((exp_over_logs numbers_rigid hd numbers_full hu).mpr h)

/-- The test for arbitrary collections of affine exponential histories.
Discard the last affine step and retain only the parent's weight.
The result is valid over every intermediate field between the algebraic
numbers and the complete logarithmic tower. -/
theorem test (hd : Discrepancy) (h0 : Numbers ≤ K) (h1 : K ≤ down Numbers)
    (p : I → Branch) (a : I → Numbersˣ) (b : I → Numbers) :
    AlgebraicIndependent K (fun i => value (.step (p i) (a i) (b i))) ↔
    LinearIndependent ℚ (weight ∘ p) := by
  let u (i : I) : K := ⟨_,h0 (a i : Numbers).property⟩
  let v (i : I) : K := ⟨_,h0 (b i).property⟩
  have hu (i : I) : u i ≠ 0 := fun h => unit_ne (a i) (congrArg Subtype.val h)
  exact (LogCode.affine_iff (z := fun i => exp (p i).value) u v hu).trans
    (parent_test hd h0 h1 p)

theorem absolute_test (hd : Discrepancy) (p : I → Branch)
    (a : I → Numbersˣ) (b : I → Numbers) :
    AlgebraicIndependent Numbers (fun i => value (.step (p i) (a i) (b i))) ↔
    LinearIndependent ℚ (weight ∘ p) :=
  test hd le_rfl (le_down _) p a b

end Branch

end MathLab.Towers

