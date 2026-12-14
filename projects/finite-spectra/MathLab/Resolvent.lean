import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Coeff
import MathLab.Windows

/-!
Scalar entries of the entire inverse of I - zT.
The formal proof works by dividing polynomials by X and does not
need power series. The last theorem uses only cyclicity and injectivity
through the previously proved operator lemmas.
-/
noncomputable section
namespace MathLab
open Topology Set Filter Polynomial

def Quasi {A : Type*} [NormedRing A] (T : A) :=
  Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0)

def U {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (T : A) (z : ℂ) :=
  Ring.inverse (1 - z • T)

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : A}

theorem Quasi.invertible (h : Quasi T) (z : ℂ) : IsUnit (1 - z • T) := by
  have he : spectralRadius ℂ T = 0 := by
    simpa using tendsto_nhds_unique
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T) (ENNReal.tendsto_ofReal h)
  apply spectrum.isUnit_one_sub_smul_of_lt_inv_radius
  simp [he]

theorem Quasi.smooth (h : Quasi T) : Differentiable ℂ (U T) := by
  intro z
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - w • T) z := by fun_prop
  exact hd.inverse (h.invertible z)

omit [CompleteSpace A] in
@[simp] theorem U_zero (T : A) : U T 0 = 1 := by simp [U]

theorem Quasi.U_right (h : Quasi T) (z : ℂ) : U T z * (1 - z • T) = 1 :=
  Ring.inverse_mul_cancel _ (h.invertible z)

theorem Quasi.U_left (h : Quasi T) (z : ℂ) : (1 - z • T) * U T z = 1 :=
  Ring.mul_inverse_cancel _ (h.invertible z)
end Algebra

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {x : H} {φ : H →L[ℂ] ℂ}

def entry (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (z : ℂ) := φ (U T z x)
def response (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (z : ℂ) := z * entry T φ x z

omit [CompleteSpace H] in
@[simp] theorem entry_zero (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) :
    entry T φ x 0 = φ x := by simp [entry]

theorem Quasi.entry_diff (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) :
    Differentiable ℂ (entry T φ x) :=
  φ.differentiable.comp (h.smooth.clm_apply (differentiable_const x))

theorem Quasi.response_diff (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) :
    Differentiable ℂ (response T φ x) :=
  differentiable_id.mul (h.entry_diff φ x)

/-- A scalar form of the elementary identity U(z)=I+z U(z)T. -/
theorem Quasi.step (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) (z : ℂ) :
    entry T φ x z - z * entry T φ (T x) z = φ x := by
  have ha := congrArg (fun S : H →L[ℂ] H => φ (S x)) (h.U_right z)
  simpa only [entry, mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, smul_apply, map_sub, map_smul,
    smul_eq_mul] using ha

/-- Cancel z from identities of continuous functions, including at z=0. -/
theorem cancel_z {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, z * f z = z * g z) : f = g := by
  apply Continuous.ext_on (dense_compl_singleton 0) hf hg
  exact fun z hz => mul_left_cancel₀ (show z ≠ 0 from hz) (he z)

theorem Quasi.strip (h : Quasi T) {P : ℂ[X]}
    (he : ∀ z, entry T φ x z = P.eval z) :
    ∀ z, entry T φ (T x) z = P.divX.eval z := by
  have hc : φ x = P.coeff 0 := by simpa [coeff_zero_eq_eval_zero] using he 0
  apply congrFun
  apply cancel_z (h.entry_diff _ _).continuous (by fun_prop)
  intro z
  have hp := congrArg (fun p : ℂ[X] => p.eval z) P.divX_mul_X_add
  simp only [eval_add, eval_mul, eval_C, eval_X] at hp
  have he' := h.step φ x z
  rw [hc, he z] at he'
  linear_combination -he' - hp

theorem Quasi.entry_not_zero (h : Quasi T) (hm : NoMiddle T) (hx : x ≠ 0) (hφ : φ ≠ 0)
    (he : ∀ z, entry T φ x z = 0) : False := by
  have hk (k : ℕ) : ∀ z, entry T φ ((T ^ k) x) z = (0 : ℂ[X]).eval z := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      simpa using h.strip ih
  obtain ⟨k, hn⟩ := hm.detect hx hφ
  exact hn (by simpa using hk k 0)

theorem Quasi.entry_not_polynomial (h : Quasi T) (hm : NoMiddle T)
    (hi : ¬FiniteDimensional ℂ H) {x : H} (hx : x ≠ 0) (hφ : φ ≠ 0) (P : ℂ[X])
    (he : ∀ z, entry T φ x z = P.eval z) : False := by
  by_cases hp : P = 0
  · exact h.entry_not_zero hm hx hφ (by simpa [hp] using he)
  · have hn : T x ≠ 0 := by simpa using hm.no_eigenvector hi hx 0
    exact h.entry_not_polynomial hm hi hn hφ P.divX (h.strip he)
termination_by P.degree
decreasing_by exact degree_divX_lt hp

theorem Quasi.response_not_polynomial (h : Quasi T) (hm : NoMiddle T)
    (hi : ¬FiniteDimensional ℂ H) (hx : x ≠ 0) (hφ : φ ≠ 0) (P : ℂ[X])
    (he : ∀ z, response T φ x z = P.eval z) : False := by
  have hc : P.coeff 0 = 0 := by simpa [response, coeff_zero_eq_eval_zero] using (he 0).symm
  have hp : P.divX * X = P := by simpa [hc] using P.divX_mul_X_add
  apply h.entry_not_polynomial hm hi hx hφ P.divX
  apply congrFun
  apply cancel_z (h.entry_diff _ _).continuous (by fun_prop)
  intro z
  change response T φ x z = z * P.divX.eval z
  have hh := congrArg (fun Q : ℂ[X] => Q.eval z) hp
  simp only [eval_mul, eval_X] at hh
  rw [he, ← hh, mul_comm]

end MathLab
