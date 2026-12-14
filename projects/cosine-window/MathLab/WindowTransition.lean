import MathLab.TravelTime
import MathLab.WindowModes

/-!
Sharp minimum and all equality cases for nonnegative profiles.
At k = π the full-width cosine just touches zero at both endpoints.
Above this threshold the optimizer can wait before and after the rise.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real
variable {k m w c : ℝ} {f g : ℝ → ℝ}

theorem cost_congr (w : ℝ) (he : EqOn f g (Icc lo hi)) : cost w f = cost w g := by
  have he' : EqOn f g (uIcc lo hi) := by rwa [uIcc_of_le lo_lt_hi.le]
  unfold cost distance
  congr 1
  · exact intervalIntegral.integral_congr fun x hx => congrArg (· ^ 2) (he' hx)
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [he' hx, he' hy]

theorem profile_nonneg (hm : 0 ≤ m) (hk : 0 < k) (hπ : k < π)
    (x : ℝ) (hx : x ∈ Icc lo hi) : 0 ≤ profile k m x := by
  have hs : 0 < sin (k * hi) :=
    sin_pos_of_pos_of_lt_pi (by unfold hi; positivity) (by unfold hi; linarith)
  have hc : 0 ≤ cos (k*(x-0)) := by
    apply cos_nonneg_of_mem_Icc
    have hl := mul_le_mul_of_nonneg_left hx.1 hk.le
    have hu := mul_le_mul_of_nonneg_left hx.2 hk.le
    unfold lo at hl
    unfold hi at hu
    constructor <;> linarith
  unfold profile speed
  positivity

theorem wave_zero (k m : ℝ) : wave k m π 0 = profile k m := by
  ext
  simp [wave, speed]

theorem mass_profile (h : sin (k*hi) ≠ 0) (m : ℝ) : mass (profile k m) = m := by
  simpa only [wave_zero] using mass_wave h sin_pi m 0

theorem cost_profile (hkw : k^2 = 2*w^2) (h : sin (k*hi) ≠ 0) (m : ℝ) :
    cost w (profile k m) = minimumCost w k * m^2 := by
  have he := cost_wave hkw h sin_pi pi_ne_zero m 0
  rw [wave_zero] at he
  simpa [deviation, errorRate, mass_profile h] using he

theorem low_equality (hf : Continuous f) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π) :
    cost w f = minimumCost w k * (mass f)^2 ↔
      EqOn f (profile k (mass f)) (Icc lo hi) := by
  refine ⟨rigidity hf hkw hk hπ, fun he => ?_⟩
  rw [cost_congr w he, cost_profile hkw (sin_hi hk hπ)]

theorem defect_zero (hf : Continuous f) (hp : ∀ x ∈ Icc lo hi, 0 ≤ f x)
    (hkw : k^2 = 2*w^2) (he : cost w f = π*k*(mass f)^2/4) :
    ∀ x ∈ Icc lo hi, f x = k * cap (mass f) (prim f lo x) := by
  rw [square_exact hf hkw (mass_pos_or_zero hp) (stays_between hf hp)] at he
  intro x hx
  by_contra hne
  have ht : 0 < ∫ y in lo..hi, defect k f y ^ 2 :=
    intervalIntegral.integral_pos lo_lt_hi ((defect_cont hf k).pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  linarith

def normalizePath (f : ℝ → ℝ) (x : ℝ) := 2 / mass f * prim f lo x - 1

theorem rescale_cap (hm : 0 < m) (z : ℝ) :
    √(1 - (2/m*z - 1)^2) = 2/m * cap m z := by
  rw [show 1 - (2/m*z - 1)^2 = (2/m)^2 * (z*(m-z)) by field_simp; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rfl

theorem journey_of_defect_zero (hf : Continuous f) (hm : 0 < mass f) (hk : 0 < k)
    (hd : ∀ x ∈ Icc lo hi, f x = k * cap (mass f) (prim f lo x)) :
    Journey k (normalizePath f) := by
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul (prim_cont hf lo)).sub continuous_const
  · simp [normalizePath]
  · rw [normalizePath, show prim f lo hi = mass f from rfl, div_mul_cancel₀ _ hm.ne']
    norm_num
  · intro x hx
    apply (((prim_has hf lo x).const_mul (2 / mass f)).sub_const 1).congr_deriv
    rw [normalizePath, rescale_cap hm, hd x hx]
    ring

/-- All equality cases for the cap lower bound. If k < π and the mass is
positive, the right side is impossible since the interval is too short. -/
theorem high_equality (hf : Continuous f) (hp : ∀ x ∈ Icc lo hi, 0 ≤ f x)
    (hm : 0 < mass f) (hkw : k^2 = 2*w^2) (hk : 0 < k) :
    cost w f = π*k*(mass f)^2/4 ↔
      ∃ c, Fits k c ∧ EqOn f (bump k (mass f) c) (Icc lo hi) := by
  constructor
  · intro he
    have hd := defect_zero hf hp hkw he
    obtain ⟨c, hc, h⟩ := (journey_of_defect_zero hf hm hk hd).classify
    refine ⟨c, hc, ?_⟩
    intro x hx
    have ht : fills k (mass f) c x = prim f lo x := by
      rw [fills, ← h x hx, normalizePath]
      field_simp
      ring
    rw [hd x hx, bump, ht]
  · rintro ⟨c, hc, he⟩
    rw [cost_congr w he, cost_bump hc hm.le hk hkw]

theorem fits_iff (hk : 0 < k) : Fits k c ↔ |c| ≤ (1 - π/k)/2 := by
  rw [Fits, lo, hi, abs_le]
  constructor
  · rintro ⟨hl, hh⟩
    constructor <;> field_simp <;> linarith
  · rintro ⟨hl, hh⟩
    field_simp at hl hh
    constructor <;> linarith

end MathLab.Window

