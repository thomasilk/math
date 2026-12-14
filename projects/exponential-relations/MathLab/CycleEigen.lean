module

public import MathLab.CycleSlopes
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

open Polynomial

/-- A derivation is linear over the field of elements it annihilates. -/
def operator (d : Delta) : End (constants d) ℂ where
  toFun := d
  map_add' := map_add _
  map_smul' c w := by
    change d ((c : ℂ) * w) = (c : ℂ) * d w
    have hc : d (c : ℂ) = 0 := c.property
    rw [d.leibniz, hc, smul_zero, add_zero, smul_eq_mul]

variable {x a y : ℂ} {d : Delta}

theorem derivative_eval (hx : d x = 1) (p : Polynomial ℚ) :
    d (aeval x p) = aeval x (derivative p) := by
  have hc : (d.compAlgebraMap ℚ).mapCoeffs p = 0 := by
    ext i
    exact d.map_algebraMap _
  rw [d.apply_aeval_eq, hc, map_zero, map_zero, zero_add, hx, smul_eq_mul, mul_one]

theorem derivative_power (hy : d y = a * y) (j : ℕ) :
    d (y^j) = j * a * y^j := by
  induction j with
  | zero => simp
  | succ j hj =>
    rw [pow_succ, d.leibniz, hj, hy, Nat.cast_succ, smul_eq_mul, smul_eq_mul]
    ring

/-- On f(x)y^j subtract the eigenvalue ja. Only the derivative of f remains. -/
theorem shifted (hx : d x = 1) (hy : d y = a * y) (ha : d a = 0)
    (j : ℕ) (p : Polynomial ℚ) (k : ℕ) :
    ((operator d - ((j : constants d) * ⟨a,ha⟩) • (1 : End (constants d) ℂ)) ^ k)
      (aeval x p * y^j) = aeval x (derivative^[k] p) * y^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', End.mul_apply, ih, Function.iterate_succ_apply', LinearMap.sub_apply,
      LinearMap.smul_apply, End.one_apply, Algebra.smul_def]
    change d (aeval x (derivative^[k] p) * y^j) -
      algebraMap (constants d) ℂ ((j : constants d) * ⟨a,ha⟩) * _ = _
    rw [d.leibniz, derivative_eval hx, derivative_power hy,
      smul_eq_mul, smul_eq_mul, map_mul, map_natCast]
    change _ + _ - (j * a) * _ = _
    ring

theorem in_eigenspace (hx : d x = 1) (hy : d y = a * y) (ha : d a = 0)
    (j : ℕ) (t : alg x) :
    (t : ℂ) * y^j ∈ (operator d).maxGenEigenspace ((j : constants d) * ⟨a,ha⟩) := by
  have ht : (t : ℂ) ∈ Algebra.adjoin ℚ {x} := t.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ht
  obtain ⟨p,hp⟩ := ht
  change aeval x p = (t : ℂ) at hp
  rw [← hp, End.mem_maxGenEigenspace]
  refine ⟨p.natDegree + 1, ?_⟩
  refine (shifted hx hy ha j p (p.natDegree + 1)).trans ?_
  rw [iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero, zero_mul]

/-- A nonzero eigenvector of an ordinary derivative with constant, nonzero
eigenvalue cannot be algebraic in a variable whose derivative is one. -/
theorem eigen_transcendental (hx : d x = 1) (hy : d y = a * y) (ha : d a = 0)
    (hn : a ≠ 0) (hz : y ≠ 0) : Transcendental (alg x) y := by
  rintro ⟨p,hp,he⟩
  let u := fun j : ℕ => (j : constants d) * ⟨a,ha⟩
  have hu : Function.Injective u := by
    intro i j h
    have hn' : (⟨a,ha⟩ : constants d) ≠ 0 := fun h => hn (congrArg Subtype.val h)
    exact Nat.cast_injective (mul_right_cancel₀ hn' h)
  let v (i : ℕ) := (p.coeff i : ℂ) * y^i
  let s := Finset.range (p.natDegree + 1)
  have he' : ∑ i ∈ s, v i = 0 := by
    rw [aeval_eq_sum_range] at he
    exact he
  have hi := (operator d).independent_maxGenEigenspace.comp hu
  have hv := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi s v
    (fun j _ => in_eigenspace hx hy ha j (p.coeff j)) he'
  apply hp
  ext1 i
  rw [Polynomial.coeff_zero]
  by_cases h : i ∈ s
  · exact Subtype.ext ((mul_eq_zero.mp (hv i h)).resolve_right (pow_ne_zero i hz))
  · exact coeff_eq_zero_of_natDegree_lt (by simp [s] at h; omega)

end MathLab.ExpCycle

