import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Statements using Mathlib only. All profiles are real and continuous on
the line. Every inequality and pointwise condition uses just [-1/2,1/2].
The mass in the constrained problem is positive. Division by zero in
the score follows Lean's convention, including the zero profile.
-/
noncomputable section
namespace Questions
open Real Set

def a : ℝ := -(1:ℝ)/2
def b : ℝ := 1/2
def m (f : ℝ → ℝ) := ∫ x in a..b, f x
def left (f : ℝ → ℝ) := ∫ x in a..0, f x
def Q (w : ℝ) (f : ℝ → ℝ) :=
  (∫ x in a..b, f x ^ 2) +
  w^2 * ∫ x in a..b, (∫ y in a..b, |x-y| * f x * f y)
def score (w : ℝ) (f : ℝ → ℝ) := w * (m f)^2 / Q w f

def cosine (k M x : ℝ) := (M/2 / sin (k*b)) * k * cos (k*x)
def clipped (k M c x : ℝ) :=
  if |k*(x-c)| ≤ π/2 then (k*M/2) * cos (k*(x-c)) else 0
def coeff (w k : ℝ) := (w^2 + k * cos (k*b) / sin (k*b)) / 2
def gap (w k : ℝ) (f : ℝ → ℝ) := Q w f - coeff w k * (m f)^2
def dev (k : ℝ) (f : ℝ → ℝ) := ∫ x in a..b, (f x - cosine k (m f) x)^2
def OK (M : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ m f = M ∧ ∀ x ∈ Icc a b, 0 ≤ f x

def paperScore : Prop :=
  ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ f : ℝ → ℝ, Continuous f →
    score w f ≤ score w (fun x => cos (√2*w*x)) ∧
    (score w f = score w (fun x => cos (√2*w*x)) →
      EqOn f (cosine (√2*w) (m f)) (Icc a b))

def sharpStability (w k : ℝ) : Prop :=
  (∀ f, Continuous f →
    (1 - k^2/π^2)*dev k f ≤ gap w k f ∧
    (left f = m f / 2 → (1 - k^2/(4*π^2))*dev k f ≤ gap w k f) ∧
    2*(k * cos (k*b) / sin (k*b))*(left f - m f/2)^2 ≤ gap w k f) ∧
  (∀ M, ∃ f, Continuous f ∧ m f = M ∧ 0 < dev k f ∧
    gap w k f = (1 - k^2/π^2)*dev k f) ∧
  (∀ M, ∃ f, Continuous f ∧ m f = M ∧ left f = M/2 ∧ 0 < dev k f ∧
    gap w k f = (1 - k^2/(4*π^2))*dev k f)

def low (w k M : ℝ) : Prop :=
  OK M (cosine k M) ∧
  ∀ f, OK M f → coeff w k * M^2 ≤ Q w f ∧
    (Q w f = coeff w k * M^2 ↔ EqOn f (cosine k M) (Icc a b))

def high (w k M : ℝ) : Prop :=
  OK M (clipped k M 0) ∧
  ∀ f, OK M f → π*k*M^2/4 ≤ Q w f ∧
    (Q w f = π*k*M^2/4 ↔
      ∃ c, |c| ≤ (1-π/k)/2 ∧ EqOn f (clipped k M c) (Icc a b))

def critical (w : ℝ) : Prop :=
  ∀ f, Continuous f → π^2*(m f)^2/4 ≤ Q w f ∧
    (Q w f = π^2*(m f)^2/4 ↔
      ∃ t : ℝ, EqOn f (fun x => cosine π (m f) x + t*π*cos (π*(x-a))) (Icc a b))

def noLowerBound (w : ℝ) : Prop :=
  ∀ M B, ∃ f, Continuous f ∧ m f = M ∧ Q w f < B

end Questions

