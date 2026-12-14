module

public import MathLab.BlockAlgebraic
public import MathLab.BlockCollision

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Polynomial
namespace Powers
variable (p : Powers I)

theorem distinct (hd : Discrepancy) {a b : ℕ} (h : p.x^a = p.x^b) : a = b := by
  have hh : aeval p.x (X^a : ℚ[X]) = aeval p.x (X^b : ℚ[X]) := by
    simp only [map_pow,aeval_X,h]
  have he := congrArg Polynomial.natDegree (transcendental_iff_injective.mp (p.transcendent hd) hh)
  simpa using he

theorem independent (hd : Discrepancy) (g : I → ℚ)
    (hg : IsAlgebraic ℚ (∑ i, g i • p.x ^ p.e i)) : ∀ i, g i = 0 := by
  let f : ℚ[X] := ∑ i, C (g i) * X ^ p.e i
  have hh : IsAlgebraic ℚ (aeval p.x f) := by
    simp only [f,map_sum,map_mul,aeval_C,map_pow,aeval_X]
    simp only [Rat.smul_def] at hg
    exact hg
  have hf : f.natDegree = 0 := by
    by_contra hn
    have hc : f.leadingCoeff ≠ 0 := by
      rw [Ne,leadingCoeff_eq_zero]
      intro hu
      exact hn (by rw [hu,natDegree_zero])
    exact p.transcendent hd (IsAlgebraic.of_aeval _ hn (mem_nonZeroDivisors_of_ne_zero hc) hh)
  intro i
  have hi := p.pos i
  have h0 : f.coeff (p.e i) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hf]; exact hi)
  unfold f at h0
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h0
  · simpa [coeff_C_mul,coeff_X_pow] using h0
  · intro k _ hki
    have he : p.e i ≠ p.e k := fun h => hki (p.injective h.symm)
    simp [coeff_C_mul,coeff_X_pow,he]

def form (hd : Discrepancy) : Form I where
  k := p.k
  other := p.other
  z i := p.x ^ p.e i
  a := p.a
  coeff i := by rw [p.one,pow_one];exact p.alg i
  nz := p.nz
  total := p.total
  directions := p.independent hd
  curve i := by
    rw [p.one,pow_one]
    let S := Algebra.adjoin ℚ ({p.x} : Set ℂ)
    have hx : p.x ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
    exact isAlgebraic_algebraMap (⟨_,S.pow_mem hx (p.e i)⟩ : S)

theorem main (hd : Discrepancy) : (p.form hd).t = p.x := by
  change p.x ^ p.e p.k = _
  rw [p.one,pow_one]

theorem vertex (hd : Discrepancy) (i : I) : p.x ^ p.e i ∈ (p.form hd).vertices :=
  (p.form hd).vertex _

theorem primary (hd : Discrepancy) : p.x ∈ (p.form hd).vertices :=
  (p.main hd) ▸ (p.form hd).vertex p.k

theorem read (hd : Discrepancy) {x : ℂ} (h : x ∈ (p.form hd).vertices) (hx : x ≠ 0) :
    ∃ i, p.x ^ p.e i = x := (Set.mem_insert_iff.mp h).resolve_left hx

end Powers
end MathLab.Blocks

