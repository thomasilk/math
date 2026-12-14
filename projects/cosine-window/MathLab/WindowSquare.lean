import MathLab.WindowEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
A second completion of the square. For nonnegative profiles, or any
profile whose primitive stays between its endpoint values, the cost is
a boundary constant plus the square of a first-order residual. This
works at every frequency. It is sharp in the high-frequency regime.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real
variable {f F V : ℝ → ℝ} {a b k w m : ℝ}

/-- The cross term only depends on the endpoints of the path. -/
theorem cross_integral (hV : Continuous V) (hf : Continuous f)
    (hF : ∀ x, HasDerivAt F (f x) x) (a b : ℝ) :
    (∫ x in a..b, V (F x) * f x) = prim V (F a) (F b) := by
  have hc : Continuous F :=
    continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have ht : Continuous (fun x => V (F x) * f x) := by fun_prop
  have hd : ∀ x ∈ uIcc a b, HasDerivAt ((prim V (F a)) ∘ F) (V (F x) * f x) x :=
    fun x _ => (prim_has hV _ _).comp x (hF x)
  rw [integral_eq_sub_of_hasDerivAt hd (ht.intervalIntegrable _ _)]
  simp

def cap (m y : ℝ) := √(y*(m-y))
theorem cap_cont (m : ℝ) : Continuous (cap m) := by unfold cap; fun_prop

theorem cap_area (hm : 0 ≤ m) : prim (cap m) 0 m = π*m^2 / 8 := by
  let g := fun x : ℝ => (m/2) * (x+1)
  have hg : ∀ x, HasDerivAt g (m/2) x := by
    intro x
    simpa [g] using (((hasDerivAt_id' x).add_const 1).const_mul (m/2))
  have he := cross_integral (cap_cont m) (continuous_const (y := m/2)) hg (-1) 1
  rw [show g (-1) = 0 by simp [g], show g 1 = m by unfold g; ring] at he
  have hh : (fun x => cap m (g x) * (m/2)) =
      (fun x => (m/2)^2 * √(1 - x^2)) := by
    ext x
    rw [cap, show g x * (m - g x) = (m/2)^2 * (1-x^2) by unfold g; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [← he, hh, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

def defect (k : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x - k * cap (mass f) (prim f lo x)

theorem defect_cont (hf : Continuous f) (k : ℝ) : Continuous (defect k f) :=
  hf.sub (continuous_const.mul ((cap_cont _).comp (prim_cont hf lo)))

theorem square_exact (hf : Continuous f) (hkw : k^2 = 2*w^2)
    (hm : 0 ≤ mass f) (hr : ∀ x ∈ Icc lo hi, prim f lo x ∈ Icc 0 (mass f)) :
    cost w f = π*k*(mass f)^2/4 + ∫ x in lo..hi, defect k f x ^ 2 := by
  have hc : Continuous (fun x => 2*k * (cap (mass f) (prim f lo x) * f x)) :=
    continuous_const.mul (((cap_cont _).comp (prim_cont hf lo)).mul hf)
  have he : (∫ x in lo..hi, 2*k * (cap (mass f) (prim f lo x) * f x)) =
      π*k*(mass f)^2/4 := by
    rw [intervalIntegral.integral_const_mul,
      cross_integral (cap_cont _) hf (prim_has hf lo), prim_init,
      show prim f lo hi = mass f from rfl, cap_area hm]
    ring
  have hc₁ : Continuous (fun x => f x ^ 2) := by fun_prop
  have hc₂ : Continuous (fun x => w^2 * (2 * prim f lo x * (prim f lo hi - prim f lo x))) := by
    have := prim_cont hf lo
    fun_prop
  have hd : Continuous (fun x => defect k f x ^ 2) := (defect_cont hf k).pow 2
  rw [cost, distance_eq lo_lt_hi.le hf (prim_has hf lo) (prim_init f lo),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    ← he, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le lo_lt_hi.le]
  intro x hx
  have hs : cap (mass f) (prim f lo x) ^ 2 = prim f lo x * (mass f - prim f lo x) :=
    Real.sq_sqrt (mul_nonneg (hr x hx).1 (sub_nonneg.mpr (hr x hx).2))
  dsimp only [defect]
  rw [show prim f lo hi = mass f from rfl]
  rw [sub_sq, mul_pow, hs, hkw]
  ring

theorem mass_pos_or_zero (hp : ∀ x ∈ Icc lo hi, 0 ≤ f x) : 0 ≤ mass f :=
  intervalIntegral.integral_nonneg lo_lt_hi.le hp

theorem stays_between (hf : Continuous f) (hp : ∀ x ∈ Icc lo hi, 0 ≤ f x)
    (x : ℝ) (hx : x ∈ Icc lo hi) : prim f lo x ∈ Icc 0 (mass f) := by
  refine ⟨intervalIntegral.integral_nonneg hx.1 (fun t ht =>
    hp t ⟨ht.1, ht.2.trans hx.2⟩), ?_⟩
  have he : 0 ≤ (∫ t in x..hi, f t) :=
    intervalIntegral.integral_nonneg hx.2 (fun t ht => hp t ⟨hx.1.trans ht.1, ht.2⟩)
  unfold mass prim
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable lo x) (hf.intervalIntegrable x hi)]
  exact le_add_of_nonneg_right he

theorem cost_cap_lower (hf : Continuous f) (hp : ∀ x ∈ Icc lo hi, 0 ≤ f x)
    (hkw : k^2 = 2*w^2) : π*k*(mass f)^2/4 ≤ cost w f := by
  rw [square_exact hf hkw (mass_pos_or_zero hp) (stays_between hf hp)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg lo_lt_hi.le fun _ _ => sq_nonneg _)

end MathLab.Window

