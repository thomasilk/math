import MathLab.Action

/-!
Extra information about a path. If it is pinned at an interior point,
we can use different oscillator arcs on either side. The two velocities
need not match at the pin. This gives an optimal cost of displacement
for the larger class of piecewise smooth paths.
-/
noncomputable section
namespace MathLab.Window
open Filter MeasureTheory Set intervalIntegral Real

variable {a b k c : ℝ} {H D : ℝ → ℝ}

def arc (k s m x : ℝ) := m * sin (k*(x-s))
def speed (k s m x : ℝ) := m*k * cos (k*(x-s))
def bend (k ℓ : ℝ) := k * cos (k*ℓ) / sin (k*ℓ)

theorem arc_has (k s m x : ℝ) : HasDerivAt (arc k s m) (speed k s m x) x := by
  have hh := ((((hasDerivAt_id' x).sub_const s).const_mul k).sin).const_mul m
  rw [show speed k s m x = m * (cos (k*(x-s)) * (k*1)) by unfold speed; ring]
  exact hh

theorem speed_has (k s m x : ℝ) :
    HasDerivAt (speed k s m) (-(k^2) * arc k s m x) x := by
  have hh := ((((hasDerivAt_id' x).sub_const s).const_mul k).cos).const_mul (m*k)
  rw [show -(k^2) * arc k s m x = m*k * (-sin (k*(x-s)) * (k*1)) by unfold arc; ring]
  exact hh

theorem arc_cont (k s m : ℝ) : Continuous (arc k s m) :=
  continuous_iff_continuousAt.mpr fun x => (arc_has k s m x).continuousAt

theorem speed_cont (k s m : ℝ) : Continuous (speed k s m) :=
  continuous_iff_continuousAt.mpr fun x => (speed_has k s m x).continuousAt

@[simp] theorem arc_zero (k s m : ℝ) : arc k s m s = 0 := by simp [arc]

theorem bend_neg (k ℓ : ℝ) : bend k (-ℓ) = -bend k ℓ := by
  simp [bend, div_neg_eq_neg_div]

theorem arc_fit {x s k : ℝ} (m : ℝ) (h : sin (k*(x-s)) ≠ 0) :
    arc k s (m / sin (k*(x-s))) x = m :=
  div_mul_cancel₀ _ h

theorem speed_fit (x s k m : ℝ) :
    speed k s (m / sin (k*(x-s))) x = m * bend k (x-s) := by
  unfold speed bend
  ring

theorem arc_min (hab : a < b) (hk : 0 ≤ k) (hs : k * (b-a) < π)
    (hH : ∀ x, HasDerivAt H (D x) x) (hD : Continuous D)
    {A g : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (g x) x)
    (hg : ∀ x, HasDerivAt g (-(k^2) * A x) x) (ha : H a = A a) (hb : H b = A b) :
    g b * A b - g a * A a ≤ action k a b H D := by
  have hc := (gapFactor_pos (sub_pos.mpr hab) hk hs).le
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg hc (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _)))
    (arc_bound hab hH hD hA hg ha hb)

/-- Cost of observing the path at c, given fixed zero endpoints at a, b.
No differentiability across a join is needed for either comparison arc. -/
theorem point_bound (hac : a < c) (hcb : c < b) (hk : 0 < k)
    (hs : k * (c-a) < π) (ht : k * (b-c) < π)
    (ha : H a = 0) (hb : H b = 0)
    (hH : ∀ x, HasDerivAt H (D x) x) (hD : Continuous D) :
    (bend k (c-a) + bend k (b-c)) * (H c)^2 ≤ action k a b H D := by
  have hl := (sin_pos_of_pos_of_lt_pi (mul_pos hk (sub_pos.mpr hac)) hs).ne'
  have hr : sin (k*(c-b)) ≠ 0 := by
    rw [← neg_sub b c, mul_neg, sin_neg]
    exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi (mul_pos hk (sub_pos.mpr hcb)) ht).ne'
  have hL := arc_min hac hk.le hs hH hD
    (arc_has k a (H c / sin (k*(c-a)))) (speed_has _ _ _)
    (by simp [ha]) (arc_fit _ hl).symm
  have hR := arc_min hcb hk.le ht hH hD
    (arc_has k b (H c / sin (k*(c-b)))) (speed_has _ _ _)
    (arc_fit _ hr).symm (by simp [hb])
  have he := add_le_add hL hR
  have hc : Continuous H :=
    continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  rw [action_adjacent k a b c hc hD, arc_zero, arc_zero, arc_fit _ hl, arc_fit _ hr,
    speed_fit, speed_fit, ← neg_sub b c, bend_neg] at he
  linarith

/-- Pinning at the midpoint doubles the lowest frequency. -/
theorem center_bound (k : ℝ) (hab : a < b) (ha : H a = 0) (hb : H b = 0)
    (hm : H ((a+b)/2) = 0)
    (hH : ∀ x, HasDerivAt H (D x) x) (hD : Continuous D) :
    gapFactor k ((b-a)/2) * (∫ x in a..b, D x ^ 2) ≤ action k a b H D := by
  let c := (a+b)/2
  have hL := action_bound k (show a < c by dsimp [c]; linarith) ha hm hH hD
  have hR := action_bound k (show c < b by dsimp [c]; linarith) hm hb hH hD
  have hd : Continuous (fun x => D x ^ 2) := by fun_prop
  have hc : Continuous H :=
    continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have he := add_le_add hL hR
  change gapFactor k (c-a) * _ + gapFactor k (b-c) * _ ≤ _ at he
  rw [action_adjacent k a b c hc hD, show c-a = (b-a)/2 by unfold c; ring,
    show b-c = (b-a)/2 by unfold c; ring, ← mul_add,
    integral_add_adjacent_intervals (hd.intervalIntegrable a c) (hd.intervalIntegrable c b)] at he
  exact he

end MathLab.Window

