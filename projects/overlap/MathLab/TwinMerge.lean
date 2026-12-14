module

public import MathLab.TwinBranchTest

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


namespace Branch

theorem linear_monomials (hd : Discrepancy) :
    LinearIndependent (down Numbers) (exp ∘ decode) :=
  (all_exponentials hd).comp (fun w => ⟨_,decoded_mem w⟩)
    (fun _ _ he => decode_injective hd (congrArg Subtype.val he))

variable [Fintype I] [Fintype J]

def total (p : I → Branch) (m : I → ℕ) : Weight := ∑ i, m i • (p i).weight

theorem monomial (p : I → Branch) (m : I → ℕ) :
    ∏ i, exp (p i).value ^ m i = exp (decode (total p m)) := by
  rw [total,map_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_nsmul,decoded,nsmul_eq_mul,Complex.exp_nat_mul]

def collect (p : I → Branch) (m : J → I → ℕ) (c : J → down Numbers) :
    Weight →₀ down Numbers :=
  ∑ j, Finsupp.single (total p (m j)) (c j)

/-- Every polynomial relation. Normalize each final affine step to
its exponential output, label a monomial by its total weight, and
collect coefficients of equal labels. -/
theorem merge (hd : Discrepancy) (p : I → Branch)
    (m : J → I → ℕ) (c : J → down Numbers) :
    ∑ j, (c j : ℂ) * ∏ i, exp (p i).value ^ m j i = 0 ↔ collect p m c = 0 := by
  let f := Finsupp.linearCombination (down Numbers) (exp ∘ decode)
  have hu : Function.Injective f := linear_monomials hd
  have he : f (collect p m c) = ∑ j, (c j : ℂ) * ∏ i, exp (p i).value ^ m j i := by
    rw [collect,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [monomial,show f = Finsupp.linearCombination (down Numbers) (exp ∘ decode) from rfl,
      Finsupp.linearCombination_single]
    rfl
  rw [← he]
  exact ⟨fun h => hu (h.trans (map_zero f).symm),fun h => by rw [h,map_zero]⟩

end Branch

end MathLab.Towers

