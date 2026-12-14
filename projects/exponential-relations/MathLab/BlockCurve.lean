module

public import MathLab.OuterFamily
public import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


/-- A single normalized sum of exponentials. The inputs lie on an
algebraic curve over the rationals along with the coefficients.
No nonzero rational combination
of them is algebraic, and there are at least two inputs. -/
structure Form (I : Type) [Fintype I] where
  k : I
  other : ∃ i, i ≠ k
  z : I → ℂ
  a : I → ℂ
  coeff : ∀ i, IsAlgebraic (Algebra.adjoin ℚ ({z k} : Set ℂ)) (a i)
  nz : ∀ i, a i ≠ 0
  curve : ∀ i, IsAlgebraic (Algebra.adjoin ℚ ({z k} : Set ℂ)) (z i)
  directions : ∀ g : I → ℚ, IsAlgebraic ℚ (∑ i, g i • z i) → ∀ i, g i = 0
  total : ∑ i, a i * exp (z i) = 1

theorem full_constants (d : Delta) : Full (constants d) :=
  fun x h => root_zero d x h fun i => ((minpoly (constants d) x).coeff i).property

theorem transfer {t x : ℂ} (hk : Full K) (ht : t ∈ K)
    (h : IsAlgebraic (Algebra.adjoin ℚ ({t} : Set ℂ)) x) : x ∈ K :=
  hk x (IsAlgebraic.tower_top_of_subalgebra_le
    (B := K.toSubalgebra) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)) h)

theorem sums_alg {R : Subalgebra ℚ ℂ} {x : I → ℂ} (h : ∀ i, IsAlgebraic R (x i)) (g : I → ℚ) :
    IsAlgebraic R (∑ i, g i • x i) := by
  suffices ∀ T : Finset I, IsAlgebraic R (∑ i ∈ T, g i • x i) from this _
  intro T
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isAlgebraic_zero
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Rat.smul_def]
    have hgi : (g i : ℂ) ∈ R := R.algebraMap_mem (g i)
    have hu : IsAlgebraic R (g i : ℂ) := isAlgebraic_algebraMap (⟨_,hgi⟩ : R)
    exact (hu.mul (h i)).add ih

theorem over_singleton {t x : ℂ} (h : x ∈ Numbers) :
    IsAlgebraic (Algebra.adjoin ℚ ({t} : Set ℂ)) x :=
  (mem_algebraicClosure_iff.mp h).extendScalars (algebraMap ℚ _).injective

namespace Form
variable (p : Form I)

abbrev t := p.z p.k
def u (i : I) := p.a i * exp (p.z i)
theorem sum_u : ∑ i, p.u i = 1 := p.total
theorem u_ne (i : I) : p.u i ≠ 0 := mul_ne_zero (p.nz i) (exp_ne_zero _)

theorem inside (hk : Full K) (ht : p.t ∈ K) (i : I) : p.z i ∈ K :=
  transfer hk ht (p.curve i)

theorem moves {d : Delta} (ht : d p.t = 0) (i : I) : d (p.z i) = 0 :=
  p.inside (full_constants d) ht i

theorem fixed_coeff {d : Delta} (ht : d p.t = 0) (i : I) : d (p.a i) = 0 :=
  transfer (full_constants d) ht (p.coeff i)

theorem transcendent (i : I) : Transcendental ℚ (p.z i) := by
  intro hi
  let g (j : I) : ℚ := if i = j then 1 else 0
  have h : (∑ j, g j • p.z j) = p.z i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [g]
    · intro j _ hji
      simp [g,hji.symm]
  exact one_ne_zero (by simpa [g] using p.directions g (h.symm ▸ hi) i : (1 : ℚ) = 0)

theorem outside_numbers : p.t ∉ Numbers :=
  fun h => p.transcendent _ (mem_algebraicClosure_iff.mp h)

/-- Over any full field missing the input, all directions remain independent. -/
theorem independent (hk : Full K) (ht : p.t ∉ K) (g : I → ℚ)
    (he : ∑ i, g i • p.z i ∈ K) : ∀ i, g i = 0 := by
  apply p.directions
  by_contra h
  have hh := IsAlgebraic.adjoin_singleton (A := ℂ) (B := ℂ) (p.transcendent p.k) h
    (sums_alg p.curve g)
  exact ht (transfer hk he hh)

theorem independent_mod (hk : Full K) (ht : p.t ∉ K) : IndependentMod K.toSubmodule p.z := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h
  apply p.independent hk ht g
  apply (Submodule.Quotient.mk_eq_zero K.toSubmodule).mp
  change K.toSubmodule.mkQ _ = 0
  rw [map_sum]
  simp only [map_smul]
  exact h

theorem assign (hk : Full K) (ht : p.t ∉ K) (b : I → ℂ) :
    ∃ f : ℂ →ₗ[ℚ] ℂ, (∀ x ∈ K, f x = 0) ∧ ∀ i, f (p.z i) = b i :=
  (p.independent_mod hk ht).assign b

end Form
end MathLab.Blocks

