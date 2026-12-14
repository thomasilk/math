module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- A field derivation. No continuity is imposed. -/
abbrev Delta := Derivation ℚ ℂ ℂ

/-- This is exactly the additive-map version of the discrepancy theorem. -/
def Discrepancy : Prop :=
  ∀ f : ℂ →+ ℂ, ∃ d : Delta, ∀ z : ℂ, d z - d (exp z) / exp z = f z

/-- The logarithmic derivative of the exponential is additive for any field derivation. -/
def rate (d : Delta) : ℂ →+ ℂ where
  toFun z := d (exp z) / exp z
  map_zero' := by simp
  map_add' x y := by
    have := exp_ne_zero x
    have := exp_ne_zero y
    rw [exp_add, d.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

/-- A derivation kills a simple algebraic root if it kills the coefficients. -/
theorem root_zero {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    [Algebra F ℂ] [IsScalarTower ℚ F ℂ] (d : Delta)
    (x : ℂ) (hx : IsAlgebraic F x)
    (ha : ∀ i, d (algebraMap F ℂ ((minpoly F x).coeff i)) = 0) : d x = 0 := by
  have hp : (minpoly F x).Separable := (minpoly.irreducible hx.isIntegral).separable
  have hn := hp.aeval_derivative_ne_zero (minpoly.aeval F x)
  have hc : (d.compAlgebraMap F).mapCoeffs (minpoly F x) = 0 := by
    ext i
    exact ha i
  have ht := d.apply_aeval_eq x (minpoly F x)
  rw [hc, map_zero, map_zero, zero_add, minpoly.aeval, map_zero, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left hn

theorem algebraic_zero (d : Delta) {x : ℂ} (hx : IsAlgebraic ℚ x) : d x = 0 :=
  root_zero d x hx fun _ => d.map_algebraMap _

/-- An arrow x → y means that y is a nonzero algebraic multiple of exp x. -/
def Step (x y : ℂ) : Prop := ∃ c : ℂ, IsAlgebraic ℚ c ∧ exp x = c * y

theorem Step.ne {x y : ℂ} (s : Step x y) : y ≠ 0 := by
  obtain ⟨c, _, h⟩ := s
  intro e
  exact exp_ne_zero x (by rw [h,e,mul_zero])

theorem Step.rate_eq {x y : ℂ} (s : Step x y) (d : Delta) :
    rate d x = d y / y := by
  obtain ⟨c, hc, h⟩ := s
  have hp : c * y ≠ 0 := h ▸ exp_ne_zero x
  have hz := left_ne_zero_of_mul hp
  change d (exp x) / exp x = _
  rw [h, d.leibniz, algebraic_zero d hc, smul_zero, add_zero, smul_eq_mul]
  exact mul_div_mul_left _ _ hz

end MathLab.ExpCycle

