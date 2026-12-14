import MathLab.PinnedArc

/-!
The scale-free denominator used for the zero-counting problem.
Use the running integral minus half the mass as the path. Its endpoints
are opposite, so a single sine arc provides the optimizer. The derivative
of that arc is the cosine profile.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real

variable {f : ℝ → ℝ} {w k : ℝ}

def lo : ℝ := -(1:ℝ)/2
def hi : ℝ := 1/2
theorem lo_lt_hi : lo < hi := by norm_num [lo, hi]
theorem unit_length : hi - lo = 1 := by norm_num [lo, hi]

def mass (f : ℝ → ℝ) := prim f lo hi
def centered (f : ℝ → ℝ) (x : ℝ) := prim f lo x - mass f / 2

def cost (w : ℝ) (f : ℝ → ℝ) :=
  (∫ x in lo..hi, f x ^ 2) + w^2 * distance lo hi f

def minimumCost (w k : ℝ) := (w^2 + bend k hi) / 2

def ideal (k m : ℝ) := arc k 0 ((m/2) / sin (k*hi))
def profile (k m : ℝ) := speed k 0 ((m/2) / sin (k*hi))

@[simp] theorem centered_lo (f : ℝ → ℝ) : centered f lo = -(mass f / 2) := by
  simp [centered]
@[simp] theorem centered_hi (f : ℝ → ℝ) : centered f hi = mass f / 2 := by
  unfold centered mass
  ring

theorem centered_has (hf : Continuous f) (x : ℝ) :
    HasDerivAt (centered f) (f x) x := (prim_has hf lo x).sub_const _

theorem cost_action (hf : Continuous f) (hkw : k^2 = 2*w^2) :
    cost w f = w^2 * (mass f)^2 / 2 + action k lo hi (centered f) f := by
  have hc : Continuous (centered f) :=
    continuous_iff_continuousAt.mpr fun x => (centered_has hf x).continuousAt
  have he : (∫ _ : ℝ in lo..hi, w^2 * (mass f)^2 / 2) = w^2 * (mass f)^2 / 2 := by
    rw [intervalIntegral.integral_const, unit_length, one_smul]
  have hc₁ : Continuous (fun x => f x ^ 2) := by fun_prop
  have hc₂ : Continuous (fun x => w^2 * (2 * prim f lo x * (prim f lo hi - prim f lo x))) := by
    have := prim_cont hf lo
    fun_prop
  have hc₃ : Continuous (fun x => f x ^ 2 - k^2 * centered f x ^ 2) := by fun_prop
  rw [cost, distance_eq lo_lt_hi.le hf (prim_has hf lo) (prim_init f lo),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    action_integral _ _ _ hc hf, ← he,
    ← intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hc₃.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by
    simp only [centered, mass, hkw]
    ring

theorem ideal_has (k m x : ℝ) : HasDerivAt (ideal k m) (profile k m x) x :=
  arc_has _ _ _ _
theorem profile_has (k m x : ℝ) :
    HasDerivAt (profile k m) (-(k^2) * ideal k m x) x := speed_has _ _ _ _
theorem profile_cont (k m : ℝ) : Continuous (profile k m) := speed_cont _ _ _

theorem sin_hi (hk : 0 < k) (hπ : k < π) : sin (k * hi) ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi (by unfold hi; positivity) (by unfold hi; linarith)).ne'

theorem ideal_hi (h : sin (k * hi) ≠ 0) (m : ℝ) : ideal k m hi = m/2 := by
  simp only [ideal, arc, sub_zero, div_mul_cancel₀ _ h]

theorem ideal_lo (h : sin (k * hi) ≠ 0) (m : ℝ) : ideal k m lo = -(m/2) := by
  rw [show lo = -hi by unfold lo hi; ring]
  simp [ideal, arc, div_mul_cancel₀ _ h]

theorem profile_hi (k m : ℝ) : profile k m hi = (m/2) * bend k hi := by
  unfold profile speed bend
  rw [sub_zero]
  ring

theorem profile_lo (k m : ℝ) : profile k m lo = profile k m hi := by
  rw [show lo = -hi by unfold lo hi; ring]
  simp [profile, speed]

def errorPath (k : ℝ) (f : ℝ → ℝ) := centered f - ideal k (mass f)
def errorRate (k : ℝ) (f : ℝ → ℝ) := f - profile k (mass f)

theorem error_has (hf : Continuous f) (k x : ℝ) :
    HasDerivAt (errorPath k f) (errorRate k f x) x :=
  (centered_has hf x).sub (ideal_has _ _ _)
theorem error_cont (hf : Continuous f) (k : ℝ) : Continuous (errorRate k f) :=
  hf.sub (profile_cont _ _)
theorem error_lo (h : sin (k * hi) ≠ 0) (f : ℝ → ℝ) : errorPath k f lo = 0 := by
  simp [errorPath, ideal_lo h]
theorem error_hi (h : sin (k * hi) ≠ 0) (f : ℝ → ℝ) : errorPath k f hi = 0 := by
  simp [errorPath, ideal_hi h]

/-- Exact error term for a general signed continuous window. -/
theorem cost_exact (hf : Continuous f) (hkw : k^2 = 2*w^2) (h : sin (k * hi) ≠ 0) :
    cost w f = minimumCost w k * (mass f)^2 +
      action k lo hi (errorPath k f) (errorRate k f) := by
  rw [cost_action hf hkw,
    action_split (centered_has hf) hf (ideal_has k (mass f)) (profile_has _ _)
      (by rw [centered_lo, ideal_lo h]) (by rw [centered_hi, ideal_hi h]),
    ideal_hi h, ideal_lo h, profile_lo, profile_hi]
  unfold minimumCost errorPath errorRate
  ring

end MathLab.Window

