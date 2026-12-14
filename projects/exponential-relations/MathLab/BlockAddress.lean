module

public import MathLab.BlockNormalize

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Row
variable (p : Row I) (q : Row J)

/-- The unordered address includes the slope and the pairs consisting
of a power and its coefficient. The intercept was normalized to one. -/
def address : ℝ × Set (ℕ × ℝ) := (p.b,Set.range fun i => (p.e i,p.a i))

theorem split_coeff (hd : Discrepancy) (h : p.root = q.root) {i : I} {j : J}
    (he : p.data.a i = q.data.a j) : p.a i = q.a j ∧ p.b = q.b := by
  have hh := (div_eq_div_iff p.denom_ne q.denom_ne).mp he
  rw [← h] at hh
  have hu : (q.a j : ℂ) - p.a i =
      ((p.a i : ℂ) * q.b - (q.a j : ℂ) * p.b) * p.root := by linear_combination -hh
  obtain ⟨h1,h2⟩ := p.affine hd (Numbers.sub_mem (q.alg j) (p.alg i))
    (Numbers.sub_mem (Numbers.mul_mem (p.alg i) q.hb) (Numbers.mul_mem (q.alg j) p.hb)) hu
  have ha := Complex.ofReal_injective (sub_eq_zero.mp h1).symm
  rw [← ha,← mul_sub] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr (p.ha i).ne')
  exact ⟨ha,Complex.ofReal_injective (sub_eq_zero.mp h3).symm⟩

theorem same (hd : Discrepancy) (h : p.root = q.root) : p.address = q.address := by
  obtain ⟨σ,hσ⟩ := p.data.uniqueness q.data hd (congrArg Complex.ofReal h)
  have he (i : I) : (p.e i,p.a i) = (q.e (σ i),q.a (σ i)) :=
    Prod.ext (hσ i).1 (p.split_coeff q hd h (hσ i).2).1
  apply Prod.ext (p.split_coeff q hd h (hσ p.k).2).2
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact ⟨σ i,(he i).symm⟩
  · rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact ⟨i,he i⟩

theorem inj_pairs : Function.Injective (fun i => (p.e i,p.a i)) :=
  fun _ _ h => p.inj (congrArg Prod.fst h)

theorem root_eq (h : p.address = q.address) : p.root = q.root := by
  obtain ⟨σ,hσ⟩ := matching p.inj_pairs q.inj_pairs (congrArg Prod.snd h)
  have hf : p.f p.root = q.f p.root := by
    have hb : p.b = q.b := congrArg Prod.fst h
    unfold f
    rw [hb]
    congr 1
    exact Fintype.sum_equiv σ _ _ (fun i => by
      rw [term,term,show p.a i = q.a (σ i) from congrArg Prod.snd (hσ i),
        show p.e i = q.e (σ i) from congrArg Prod.fst (hσ i)])
  exact q.solve.unique ⟨p.spec.1,hf.symm.trans p.spec.2⟩ q.spec

theorem same_iff (hd : Discrepancy) : p.root = q.root ↔ p.address = q.address :=
  ⟨p.same q hd,p.root_eq q⟩

end Row

variable {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)] (p : ∀ i, Row (A i))
  (j : ∀ i, A i)

def values (u : Σ i, A i) : ℂ :=
  if u.2 = j u.1 then ((p u.1).root : ℂ) else exp (((p u.1).root : ℂ) ^ (p u.1).e u.2)

theorem address_test (hd : Discrepancy) :
    AlgebraicIndependent Outer.L (values p j) ↔ Function.Injective (fun i => (p i).address) := by
  change AlgebraicIndependent Outer.L (power_values (fun i => (p i).data) j) ↔ _
  rw [power_test _ _ hd]
  constructor
  · intro h i k e
    exact h (congrArg Complex.ofReal ((p i).root_eq (p k) e))
  · intro h i k e
    exact h ((p i).same (p k) hd (Complex.ofReal_injective e))

end MathLab.Blocks

