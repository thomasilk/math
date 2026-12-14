module

public import MathLab.BlockAll
public import MathLab.BlockPowerSame

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Powers
variable (p : Powers I) (q : Powers J)

theorem subset_exponents (hd : Discrepancy) (h : p.x = q.x) : Set.range p.e ⊆ Set.range q.e := by
  rintro _ ⟨i,rfl⟩
  have he := p.vertices_eq q hd (p.equivalent_of_eq q hd h)
  obtain ⟨j,hj⟩ := q.read hd (he ▸ p.vertex hd i) (pow_ne_zero _ p.hx)
  rw [← h] at hj
  exact ⟨j,p.distinct hd hj⟩

theorem exponents_eq (hd : Discrepancy) (h : p.x = q.x) : Set.range p.e = Set.range q.e :=
  Set.Subset.antisymm (p.subset_exponents q hd h) (q.subset_exponents p hd h.symm)

end Powers

variable {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)] (p : ∀ i, Powers (A i))
  (j : ∀ i, A i)

def power_values (u : Σ i, A i) : ℂ :=
  if u.2 = j u.1 then (p u.1).x else exp ((p u.1).x ^ (p u.1).e u.2)

/-- For monomials one can test the inputs for equality without
looking at either the supports or the coefficients. -/
theorem power_test (hd : Discrepancy) :
    AlgebraicIndependent Outer.L (power_values p j) ↔ Function.Injective (fun i => (p i).x) := by
  have he : power_values p j = entries (fun i => (p i).form hd) j := by
    funext i
    unfold power_values entries Form.value
    rw [(p i.1).main]
    rfl
  rw [he,classification _ _ hd]
  exact ⟨fun h _ _ e => h _ _ (Powers.equivalent_of_eq _ _ hd e),
    fun h _ _ e => h (Powers.eq_of_equivalent _ _ hd e)⟩

end MathLab.Blocks

