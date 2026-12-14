import MathLab.DirichletEnergy

/-!
For a path Z on an interval and its velocity f, measure the integral of
f² − k²Z². The critical path is an arc of the harmonic oscillator.
Subtracting the arc gives an exact boundary term and a remainder with
an explicit lower bound. No assumption on the sign of f is required.
-/
noncomputable section
namespace MathLab.Window
open Filter MeasureTheory Set intervalIntegral Real

variable {a b k : ℝ} {Z f A g : ℝ → ℝ}

def action (k a b : ℝ) (Z f : ℝ → ℝ) :=
  (∫ x in a..b, f x ^ 2) - k ^ 2 * (∫ x in a..b, Z x ^ 2)

def gapFactor (k length : ℝ) := 1 - k^2 / (π / length)^2

theorem action_integral (k a b : ℝ) (hZ : Continuous Z) (hf : Continuous f) :
    action k a b Z f = ∫ x in a..b, (f x ^ 2 - k^2 * Z x ^ 2) := by
  have hc : Continuous (fun x => k^2 * Z x ^ 2) := by fun_prop
  have hc' : Continuous (fun x => f x ^ 2) := by fun_prop
  rw [intervalIntegral.integral_sub (hc'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  rfl

theorem action_adjacent (k a b c : ℝ) (hZ : Continuous Z) (hf : Continuous f) :
    action k a c Z f + action k c b Z f = action k a b Z f := by
  have hc : Continuous (fun x => f x ^ 2 - k^2 * Z x ^ 2) := by fun_prop
  simp only [action_integral k _ _ hZ hf]
  exact integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

theorem action_bound (k : ℝ) (hab : a < b) (ha : Z a = 0) (hb : Z b = 0)
    (hZ : ∀ x, HasDerivAt Z (f x) x) (hf : Continuous f) :
    gapFactor k (b-a) * (∫ x in a..b, f x ^ 2) ≤ action k a b Z f := by
  have hp : 0 < (π/(b-a))^2 := pow_pos (div_pos pi_pos (sub_pos.mpr hab)) _
  have he := mul_le_mul_of_nonneg_left (dirichlet hab ha hb hZ hf)
    (div_nonneg (sq_nonneg k) hp.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne'] at he
  unfold action gapFactor
  linarith

theorem gapFactor_pos (ha : 0 < a) (hk : 0 ≤ k) (hs : k * a < π) :
    0 < gapFactor k a := by
  apply sub_pos.mpr
  have hp := (lt_div_iff₀ ha).mpr hs
  exact (div_lt_one (pow_pos (div_pos pi_pos ha) 2)).mpr
    (pow_lt_pow_left₀ hp hk (by decide))

theorem action_split (hZ : ∀ x, HasDerivAt Z (f x) x) (hf : Continuous f)
    (hA : ∀ x, HasDerivAt A (g x) x) (hg : ∀ x, HasDerivAt g (-(k^2) * A x) x)
    (ha : Z a = A a) (hb : Z b = A b) :
    action k a b Z f = g b * A b - g a * A a + action k a b (Z-A) (f-g) := by
  have hzc : Continuous Z :=
    continuous_iff_continuousAt.mpr fun x => (hZ x).continuousAt
  have hac : Continuous A :=
    continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  have hgc : Continuous g :=
    continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  let R := fun x => -(k^2) * A x * (2 * Z x - A x) + g x * (2 * f x - g x)
  have hc : Continuous R := by unfold R; fun_prop
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t => g t * (2 * Z t - A t)) (R x) x := by
    intro x _
    exact (hg x).fun_mul (((hZ x).const_mul 2).sub (hA x))
  have he : (∫ x in a..b, R x) = g b * A b - g a * A a := by
    rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), ha, hb]
    ring
  have hc' : Continuous (fun x => (f-g) x ^ 2 - k^2 * (Z-A) x ^ 2) := by fun_prop
  rw [action_integral _ _ _ hzc hf, ← he, action_integral _ _ _ (hzc.sub hac) (hf.sub hgc),
    ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by
    simp only [R, Pi.sub_apply]
    ring

/-- Stability around a prescribed oscillator arc, including an explicit
penalty for changing the velocity without changing the endpoints. -/
theorem arc_bound (hab : a < b)
    (hZ : ∀ x, HasDerivAt Z (f x) x) (hf : Continuous f)
    (hA : ∀ x, HasDerivAt A (g x) x) (hg : ∀ x, HasDerivAt g (-(k^2) * A x) x)
    (ha : Z a = A a) (hb : Z b = A b) :
    g b * A b - g a * A a + gapFactor k (b-a) * (∫ x in a..b, ((f-g) x)^2)
      ≤ action k a b Z f := by
  rw [action_split hZ hf hA hg ha hb]
  apply add_le_add_right
  have hgc : Continuous g :=
    continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  exact action_bound _ hab (by simp [ha]) (by simp [hb])
    (fun x => (hZ x).sub (hA x)) (hf.sub hgc)

end MathLab.Window

