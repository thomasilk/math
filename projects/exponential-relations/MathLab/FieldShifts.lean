module

public import MathLab.FieldDuality
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open Polynomial
variable {ι : Type} {K : Type} [Field K]
variable {z : ι → ℂ} {a : ι → Liouvillian} {t : ℂ}

/-- Read one exponent by the multiplicity at its own root. -/
theorem multiplicity_at {b : ι → K} (hb : Function.Injective b) {T : Finset ι}
    {j : ι} (hj : j ∈ T) (r : ι → ℕ) :
    rootMultiplicity (b j) (∏ i ∈ T, (X - C (b i)) ^ r i) = r j := by
  classical
  let Q : Polynomial K := ∏ i ∈ T.erase j, (X - C (b i)) ^ r i
  have hh : ¬ Q.IsRoot (b j) := by
    change eval (b j) Q ≠ 0
    unfold Q
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun i hi => ?_)
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hb.ne (Ne.symm (Finset.mem_erase.mp hi).1)))
  have hn : Q ≠ 0 := by
    intro he
    apply hh
    rw [he]
    exact eval_zero
  have he := Finset.prod_erase_mul T (fun i => (X - C (b i)) ^ r i) hj
  rw [← he, rootMultiplicity_mul_X_sub_C_pow hn, rootMultiplicity_eq_zero hh, zero_add]

/-- Linear factors with distinct roots are multiplicatively independent modulo
the coefficient field when evaluated at a transcendental number. -/
theorem shift_products {B : IntermediateField ℚ ℂ} {b : ι → B}
    (ht : Transcendental B t) (hb : Function.Injective b) :
    Products B (fun i => t - (b i : ℂ)) := by
  intro T r s c he j hj
  let p (f : ι → ℕ) : Polynomial B := ∏ i ∈ T, (X - C (b i)) ^ f i
  have hn : p r ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    pow_ne_zero _ (monic_X_sub_C (b i)).ne_zero)
  have heq : p r = C c * p s := by
    apply transcendental_iff_injective.mp ht
    simp only [p, map_mul, map_prod, map_pow, map_sub, aeval_X, aeval_C]
    exact he
  have hu : C c * p s ≠ 0 := heq ▸ hn
  have hv := congrArg (rootMultiplicity (b j)) heq
  rw [rootMultiplicity_mul hu,rootMultiplicity_C,zero_add] at hv
  exact (multiplicity_at hb hj r).symm.trans (hv.trans (multiplicity_at hb hj s))

theorem transcendental_small (ht : t ∉ Liouvillian) : Transcendental Liouvillian t :=
  fun h => ht (Liouvillian_complete.1 t h)

/-- Any choices of logarithms of all distinct elementary translates of the
same non-elementary parameter in A are jointly algebraically independent. -/
theorem shifts (hd : Discrepancy) (ht : t ∈ A) (hn : t ∉ Liouvillian)
    (ha : Function.Injective a) (hz : ∀ i, exp (z i) = t - (a i : ℂ)) :
    AlgebraicIndependent Liouvillian z := by
  have hu : ∀ i, exp (z i) ∈ A := fun i =>
    hz i ▸ A.sub_mem ht (elementary_A (a i).property)
  apply (log_products_iff hd hu).mpr
  rw [show (exp ∘ z) = fun i => t - (a i : ℂ) from funext hz]
  exact shift_products (transcendental_small hn) ha

theorem all_shifts (hd : Discrepancy) (ht : t ∈ A) (hn : t ∉ Liouvillian) :
    AlgebraicIndependent Liouvillian (fun a : Liouvillian => log (t - (a : ℂ))) := by
  apply shifts hd ht hn Function.injective_id
  intro a
  exact exp_log (sub_ne_zero.mpr (fun h => hn (h ▸ a.property)))

end MathLab.ClosedTuples

