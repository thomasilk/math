import LCM.Kernel
import LCM.AverageTransform

/-!
Mellin transform of a one-sided comparison function.
The difference quotients in Kernel remove the apparent poles at one.
-/
noncomputable section
namespace LCM
open Chebyshev MeasureTheory Set ArithmeticFunction Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt Topology

open RiemannZeta

def comparison (p : Test) (x : ℝ) :=
  p.scale * x^p.rate - p.weight * deficit x

theorem comparison_measurable (p : Test) : Measurable (comparison p) :=
  (measurable_const.mul (measurable_id.pow_const p.rate)).sub
    (measurable_const.mul ((measurable_id.mul measurable_const).sub average_measurable))

/-- Transform of a real monomial, on the tail from one. -/
theorem power_transform (C p : ℝ) {s : ℂ} (hs : p < s.re) :
    IntegrableOn (fun x : ℝ => ((C * x^p : ℝ):ℂ) * (x:ℂ)^(-s-1)) (Ioi (1:ℝ)) ∧
    (∫ x in Ioi (1:ℝ), ((C * x^p : ℝ):ℂ) * (x:ℂ)^(-s-1)) = C/(s-p) := by
  let a := (p:ℂ) - s - 1
  have ha : a.re < -1 := by simp only [a, Complex.sub_re, Complex.ofReal_re, Complex.one_re]; linarith
  have he : EqOn (fun x : ℝ => ((C * x^p : ℝ):ℂ) * (x:ℂ)^(-s-1))
      (fun x : ℝ => (C:ℂ) * (x:ℂ)^a) (Ioi 1) := by
    intro x hx
    have hp : 0 < x := zero_lt_one.trans hx
    have hne := Complex.ofReal_ne_zero.mpr hp.ne'
    dsimp only [a]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hp.le, mul_assoc,
      ← Complex.cpow_add _ _ hne]
    congr 2
    ring
  constructor
  · apply IntegrableOn.congr_fun _ he.symm measurableSet_Ioi
    exact (integrableOn_Ioi_cpow_of_lt ha zero_lt_one).const_mul (C:ℂ)
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
      integral_Ioi_cpow_of_lt ha zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    rw [show a + 1 = -(s - p) by unfold a; ring, div_neg]
    ring

theorem comparison_transform (p : Test) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (comparison p x : ℂ) * (x:ℂ)^(-s-1)) (Ioi (1:ℝ)) ∧
    (∫ x in Ioi (1:ℝ), (comparison p x : ℂ) * (x:ℂ)^(-s-1)) =
      regular p s - factor p s * (deriv poleFactor s / poleFactor s) := by
  obtain ⟨hl, el⟩ := power_transform p.scale p.rate (p.upper.trans hs)
  obtain ⟨hr, er⟩ := power_transform (Real.log 2) 1 hs
  have ha := average_integrable hs
  let f (x : ℝ) := ((p.scale * x^p.rate : ℝ):ℂ) * (x:ℂ)^(-s-1)
  let g (x : ℝ) := ((Real.log 2 * x^(1:ℝ) : ℝ):ℂ) * (x:ℂ)^(-s-1)
  let j (x : ℝ) := (average x:ℂ) * (x:ℂ)^(-s-1)
  let b (x : ℝ) := (p.weight:ℂ) * (g x - j x)
  have he : (fun x : ℝ => (comparison p x : ℂ) * (x:ℂ)^(-s-1)) = f - b := by
    funext x
    simp only [comparison, deficit, Complex.ofReal_mul, Complex.ofReal_sub, Pi.sub_apply,
      b, f, g, j, Real.rpow_one]
    ring
  rw [he]
  have hi : IntegrableOn b (Ioi (1:ℝ)) := (hr.sub ha).const_mul (p.weight:ℂ)
  refine ⟨hl.sub hi, ?_⟩
  erw [integral_sub hl hi]
  unfold b
  rw [integral_const_mul]
  erw [integral_sub hr ha, el, er, average_transform hs,
    zeta_factor hs, regular_eq p (one_ne_of_right hs), factor, kernel_eq (one_ne_of_right hs)]
  push_cast
  ring

end LCM
