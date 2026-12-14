module

public import MathLab.CycleClassification
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

open Polynomial

/-- All complex algebraic numbers. -/
abbrev Numbers := algebraicClosure ℚ ℂ

variable {x y : ℂ} {p q : Polynomial Numbers}

theorem coeff_alg (x : ℂ) (c : Numbers) :
    IsAlgebraic (alg x) (algebraMap Numbers ℂ c) := by
  have hc : IsAlgebraic ℚ (algebraMap Numbers ℂ c) := mem_algebraicClosure_iff.mp c.property
  exact hc.extendScalars (algebraMap ℚ (alg x)).injective

theorem poly_alg (x : ℂ) (p : Polynomial Numbers) : IsAlgebraic (alg x) (aeval x p) := by
  have hx : IsAlgebraic (alg x) x :=
    isAlgebraic_algebraMap (A := ℂ) (⟨x,Algebra.subset_adjoin (Set.mem_singleton _)⟩ : alg x)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact (coeff_alg x c).mul (hx.pow n)

/-- An algebraic value of a nonconstant polynomial with algebraic
coefficients makes the argument algebraic over the same base. -/
theorem argument_alg (hp : p.natDegree ≠ 0) (h : IsAlgebraic (alg y) (aeval x p)) :
    IsAlgebraic (alg y) x := by
  let B := Algebra.adjoin (alg y) (Set.range (algebraMap Numbers ℂ))
  have hb : Algebra.IsAlgebraic (alg y) B := by
    rw [← Subalgebra.isAlgebraic_iff,Algebra.isAlgebraic_adjoin_iff]
    rintro u ⟨c,rfl⟩
    exact coeff_alg y c
  let f : Numbers →+* B := (algebraMap Numbers ℂ).codRestrict B
    (fun c => Algebra.subset_adjoin ⟨c,rfl⟩)
  have he : aeval x (p.map f) = aeval x p := by
    rw [aeval_def,aeval_def,eval₂_map]
    rfl
  have hd : (p.map f).natDegree ≠ 0 := by rw [natDegree_map]; exact hp
  have hn : (p.map f).leadingCoeff ≠ 0 := by
    rw [Ne,leadingCoeff_eq_zero]
    intro hz
    exact hd (by rw [hz,natDegree_zero])
  have hu : IsAlgebraic B (aeval x (p.map f)) := by
    rw [he]
    have hj : Function.Injective (algebraMap (alg y) B) := by
      intro a b e
      exact Subtype.ext (congrArg (fun t : B => (t : ℂ)) e)
    exact h.extendScalars hj
  exact (IsAlgebraic.of_aeval _ hd (mem_nonZeroDivisors_of_ne_zero hn) hu).restrictScalars (alg y)

/-- No irreducibility check is needed for equations of this form. -/
theorem Edge.of_polynomials (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : p.natDegree ≠ 0) (hq : q.natDegree ≠ 0) (h : aeval (exp x) p = aeval y q) :
    Edge x y := by
  refine ⟨hx,hy,argument_alg hp ?_,argument_alg hq ?_⟩
  · rw [h]; exact poly_alg _ _
  · rw [← h]; exact poly_alg _ _

theorem Edge.of_poly (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : p.natDegree ≠ 0) (h : exp x = aeval y p) : Edge x y :=
  Edge.of_polynomials (p := X) hx hy (by simp) hp (by rw [aeval_X,h])

theorem Coupled.of_poly (hx : x ≠ 0) (hp : p.natDegree ≠ 0) (h : exp x = aeval x p) :
    Coupled x :=
  let he := Edge.of_poly hx hx hp h
  ⟨hx,he.forward,he.backward⟩

end MathLab.ExpCycle

