module

public import MathLab.TwinQuotient
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


namespace Branch

/-- The first exponential extension of the algebraic numbers. -/
abbrev Base := stage Numbers.toSubmodule

theorem base_le : Numbers ≤ Base :=
  fun _ h => inside_stage h

/-- Look back two steps. The last affine coefficients are irrelevant.
The penultimate translation is irrelevant as well. -/
theorem delay (hd : Discrepancy) (p : I → Branch)
    (a c : I → Numbersˣ) (b d : I → Numbers) :
    AlgebraicIndependent Base (fun i =>
      value (.step (.step (p i) (a i) (b i)) (c i) (d i))) ↔
    LinearIndependent ℚ (fun i => restricted (p i) (a i)) := by
  let z i := value (.step (p i) (a i) (b i))
  let u (i : I) : Base := ⟨_,base_le (c i : Numbers).property⟩
  let v (i : I) : Base := ⟨_,base_le (d i).property⟩
  have hu (i : I) : u i ≠ 0 := fun h => unit_ne (c i) (congrArg Subtype.val h)
  have hz (i : I) : z i ∈ up Base := up_mono base_le (in_up _)
  exact (LogCode.affine_iff (z := exp ∘ z) u v hu).trans
    ((pure_exp numbers_rigid.rise hd hz).trans (value_mod hd p a b))

/-- With translations alone, two discarded terminal steps leave
exactly the prefix, including the seed. -/
theorem prefixes (hd : Discrepancy) (p : I → Branch) (b d : I → Numbers) :
    AlgebraicIndependent Base (fun i => value (.step (.step (p i) 1 (b i)) 1 (d i))) ↔
      Function.Injective p := by
  rw [delay hd p (fun _ => 1) (fun _ => 1) b d]
  constructor
  · intro h i j he
    exact h.injective (by rw [he])
  · intro h
    have hi := (Finsupp.linearIndependent_single_one Numbers (Option Branch)).restrict_scalars' ℚ
    exact hi.comp (fun i => some (p i)) (fun _ _ he => h (Option.some.inj he))

end Branch

end MathLab.Towers

