import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
The double integral with the distance kernel equals an integral of a
quadratic polynomial in the cumulative mass. The identity also holds for
signed continuous profiles. All primitives are real functions.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral

def prim (f : ℝ → ℝ) (a x : ℝ) := ∫ t in a..x, f t

theorem prim_has {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (prim f a) (f x) x :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_cont {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (prim f a) := continuous_iff_continuousAt.mpr fun x =>
  (prim_has hf a x).continuousAt

@[simp] theorem prim_init (f : ℝ → ℝ) (a : ℝ) : prim f a a = 0 := by simp [prim]

variable {f F : ℝ → ℝ} {a b x : ℝ}

theorem left_distance (hf : Continuous f) (hF : ∀ y, HasDerivAt F (f y) y)
    (ha : F a = 0) (hx : a ≤ x) :
    ∫ y in a..x, |x-y| * f y = ∫ y in a..x, F y := by
  have he : ∫ y in a..x, |x-y| * f y = ∫ y in a..x, (x-y) * f y := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hx]
    exact fun y hy => by dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  rw [he, integral_mul_deriv_eq_deriv_mul (u := fun y => x-y) (v := F)
    (u' := fun _ => -1) (fun y _ => (hasDerivAt_id' y).const_sub x)
    (fun y _ => hF y) (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  simp [ha]

theorem right_distance (hf : Continuous f) (hF : ∀ y, HasDerivAt F (f y) y)
    (hx : x ≤ b) :
    ∫ y in x..b, |x-y| * f y = (b-x)*F b - ∫ y in x..b, F y := by
  have he : ∫ y in x..b, |x-y| * f y = ∫ y in x..b, (y-x) * f y := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hx]
    exact fun y hy => by dsimp only; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  rw [he, integral_mul_deriv_eq_deriv_mul (u := fun y => y-x) (v := F)
    (u' := fun _ => 1) (fun y _ => (hasDerivAt_id' y).sub_const x)
    (fun y _ => hF y) (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  simp

/-- Potential of the profile at a point in the integration interval. -/
def potential (F : ℝ → ℝ) (a b x : ℝ) :=
  (b-x)*F b + 2 * prim F a x - prim F a b

theorem potential_eq (hf : Continuous f) (hF : ∀ y, HasDerivAt F (f y) y)
    (ha : F a = 0) (hx : a ≤ x) (hb : x ≤ b) :
    ∫ y in a..b, |x-y| * f x * f y = f x * potential F a b x := by
  have hc : Continuous F :=
    continuous_iff_continuousAt.mpr fun y => (hF y).continuousAt
  have hg : Continuous (fun y => |x-y| * f y) := by fun_prop
  have he : (fun y => |x-y| * f x * f y) = fun y => f x * (|x-y| * f y) := by
    ext y
    ring
  rw [he, intervalIntegral.integral_const_mul,
    ← integral_add_adjacent_intervals (hg.intervalIntegrable a x) (hg.intervalIntegrable x b),
    left_distance hf hF ha hx, right_distance hf hF hb]
  unfold potential prim
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable a x) (hc.intervalIntegrable x b)]
  ring

theorem potential_has (hF : Continuous F) (a b x : ℝ) :
    HasDerivAt (potential F a b) (2 * F x - F b) x := by
  have hh := ((((hasDerivAt_id' x).const_sub b).mul_const (F b)).add
    ((prim_has hF a x).const_mul 2)).sub_const (prim F a b)
  rw [show 2 * F x - F b = -1 * F b + 2 * F x by ring]
  exact hh

def distance (a b : ℝ) (f : ℝ → ℝ) :=
  ∫ x in a..b, (∫ y in a..b, |x-y| * f x * f y)

theorem distance_eq (hab : a ≤ b) (hf : Continuous f) (hF : ∀ y, HasDerivAt F (f y) y)
    (ha : F a = 0) :
    distance a b f = ∫ x in a..b, 2 * F x * (F b - F x) := by
  have hc : Continuous F :=
    continuous_iff_continuousAt.mpr fun y => (hF y).continuousAt
  have hd : Continuous (fun x => 2 * F x - F b) := by fun_prop
  have he : distance a b f = ∫ x in a..b, potential F a b x * f x := by
    unfold distance
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    dsimp only
    rw [potential_eq hf hF ha hx.1 hx.2, mul_comm]
  rw [he, integral_mul_deriv_eq_deriv_mul (u := potential F a b) (v := F)
    (u' := fun x => 2 * F x - F b) (fun x _ => potential_has hc a b x)
    (fun x _ => hF x) (hd.intervalIntegrable _ _) (hf.intervalIntegrable _ _), ha, mul_zero,
    sub_zero]
  have hb : potential F a b b = prim F a b := by unfold potential; ring
  rw [hb]
  unfold prim
  have hint₁ : Continuous (fun x => F x * F b) := by fun_prop
  have hint₂ : Continuous (fun x => (2 * F x - F b) * F x) := by fun_prop
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
    (hint₁.intervalIntegrable _ _) (hint₂.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by ring

end MathLab.Window
