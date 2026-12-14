module

public import MathLab.CycleDerivative
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- The subfield killed by one particular derivation. -/
def constants (d : Delta) : IntermediateField ℚ ℂ where
  carrier := {t | d t = 0}
  zero_mem' := map_zero _
  one_mem' := d.map_one_eq_zero
  add_mem' := fun hx hy => by simp only [Set.mem_ofPred] at *; rw [map_add, hx, hy, add_zero]
  mul_mem' := fun hx hy => by
    simp only [Set.mem_ofPred] at *
    rw [d.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  inv_mem' := fun _ h => by simp only [Set.mem_ofPred] at *; rw [d.leibniz_inv, h, smul_zero]
  algebraMap_mem' := d.map_algebraMap

/-- Polynomials in one complex number, with rational coefficients. -/
abbrev alg (x : ℂ) := Algebra.adjoin ℚ ({x} : Set ℂ)

theorem through_relation (d : Delta) {x y : ℂ} (ha : IsAlgebraic (alg x) y)
    (hx : d x = 0) : d y = 0 := by
  have h : alg x ≤ (constants d).toSubalgebra := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  have hy : IsAlgebraic (constants d) y := ha.tower_top_of_subalgebra_le h
  exact root_zero d y hy fun i => ((minpoly (constants d) y).coeff i).property

/-- Neither coordinate is constant on the algebraic curve through (x, exp x).
Both directions are explicit so specializations at constant points are excluded. -/
structure Coupled (x : ℂ) : Prop where
  nz : x ≠ 0
  forward : IsAlgebraic (alg x) (exp x)
  backward : IsAlgebraic (alg (exp x)) x

/-- The logarithmic tangent slope of this algebraic dependence. -/
def Slope (x a : ℂ) : Prop := ∀ d : Delta, d (exp x) = a * d x * exp x

variable {x a : ℂ}

theorem Coupled.moving (h : Coupled x) (hd : Discrepancy) :
    ∃ d : Delta, d x ≠ 0 := by
  obtain ⟨d, hv⟩ := hd (AddMonoidHom.id ℂ)
  refine ⟨d, fun he => h.nz ?_⟩
  have hy := through_relation d h.forward he
  simpa only [he, hy, zero_div, sub_self, AddMonoidHom.id_apply] using (hv x).symm

theorem Coupled.slope (h : Coupled x) (hd : Discrepancy) : ∃ a : ℂ, Slope x a := by
  obtain ⟨e, he⟩ := h.moving hd
  refine ⟨e (exp x) / (e x * exp x), ?_⟩
  intro d
  have hh := through_relation ((e x) • d - (d x) • e) h.forward (by
    simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, sub_eq_zero, mul_comm])
  simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, sub_eq_zero] at hh
  have := exp_ne_zero x
  field_simp
  linear_combination hh

theorem Slope.rate_eq (h : Slope x a) (d : Delta) : rate d x = a * d x := by
  change d (exp x) / exp x = _
  rw [h, mul_div_cancel_right₀ _ (exp_ne_zero x)]

theorem Slope.nonzero (h : Slope x a) (hx : Coupled x) (hd : Discrepancy) : a ≠ 0 := by
  obtain ⟨d, hv⟩ := hx.moving hd
  intro ha
  exact hv (through_relation d hx.backward (by rw [h, ha, zero_mul, zero_mul]))

theorem Slope.ne_one (h : Slope x a) (hx : Coupled x) (hd : Discrepancy) : a ≠ 1 := by
  obtain ⟨d, hv⟩ := hd (AddMonoidHom.id ℂ)
  intro ha
  have hp := hv x
  change d x - rate d x = x at hp
  rw [h.rate_eq, ha, one_mul, sub_self] at hp
  exact hx.nz hp.symm

end MathLab.ExpCycle

