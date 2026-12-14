module

public import MathLab.BlockCurve
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}



open Polynomial

namespace Rates
variable {d : Delta} {x y : ℂ}

theorem power (hy : d y = y) (n : ℕ) : d (y^n) = (n : ℚ) • y^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [d.leibniz_pow,hy,Nat.add_sub_cancel,smul_eq_mul,← pow_succ,Rat.smul_def]
    simp [nsmul_eq_mul]

/-- If Dx=1 and Dy=y, the terms x^j y^n are generalized eigenvectors
for D with eigenvalue n. The degree in x determines the number of steps. -/
theorem monomial_space (hx : d x = 1) (hy : d y = y) (n j : ℕ) :
    x^j * y^n ∈ End.genEigenspace d.toLinearMap (n : ℚ) ⊤ := by
  rw [End.mem_genEigenspace_top]
  let A : End ℚ ℂ := d.toLinearMap - (n : ℚ) • 1
  suffices ∀ j : ℕ, (A^(j+1)) (x^j * y^n) = 0 from ⟨j+1,LinearMap.mem_ker.mpr (this j)⟩
  intro k
  induction k with
  | zero =>
    rw [pow_zero,one_mul,pow_one]
    change d (y^n) - (n : ℚ) • y^n = 0
    exact sub_eq_zero.mpr (power hy n)
  | succ k ih =>
    have h : A (x^(k+1) * y^n) = (k+1) • (x^k * y^n) := by
      change d (x^(k+1) * y^n) - (n : ℚ) • (x^(k+1) * y^n) = _
      rw [d.leibniz,power hy,d.leibniz_pow,hx,Nat.add_sub_cancel]
      simp only [nsmul_eq_mul,Rat.smul_def,smul_eq_mul,mul_one]
      ring
    rw [pow_succ,End.mul_apply,h,map_nsmul,ih,smul_zero]

theorem coeff_space (hx : d x = 1) (hy : d y = y) (n : ℕ)
    (b : Algebra.adjoin ℚ ({x} : Set ℂ)) :
    b • y^n ∈ End.genEigenspace d.toLinearMap (n : ℚ) ⊤ := by
  obtain ⟨p,hp⟩ := Algebra.adjoin_eq_exists_aeval ℚ x b
  change (b : ℂ) * y^n ∈ _
  rw [← hp]
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,add_mul]
    exact Submodule.add_mem _ hp hq
  | monomial j a =>
    rw [aeval_monomial,mul_assoc,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (monomial_space hx hy n j)

/-- The derivative of a nonconstant element of a function field of one
variable cannot be a logarithmic derivative in that same field. -/
theorem no_relation (hx : d x = 1) (hy : d y = y) (hn : y ≠ 0) :
    Transcendental (Algebra.adjoin ℚ ({x} : Set ℂ)) y := by
  rintro ⟨f,hf,he⟩
  have hi := (End.independent_genEigenspace d.toLinearMap ⊤).comp
    (Nat.cast_injective (R := ℚ))
  rw [aeval_eq_sum_range] at he
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi _ _
    (fun n _ => coeff_space hx hy n (f.coeff n)) he f.natDegree
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  change ((f.leadingCoeff : Algebra.adjoin ℚ ({x} : Set ℂ)) : ℂ) * y^f.natDegree = 0 at h
  have hh := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hn)
  exact hf (leadingCoeff_eq_zero.mp (Subtype.ext hh))

end Rates
end MathLab.Blocks

