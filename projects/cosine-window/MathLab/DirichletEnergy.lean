import MathLab.WindowDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Sharp one-dimensional Poincaré inequality from a completed square.
We use a nonsingular tangent before taking a one-sided limit. This way
the products at the endpoints are genuine evaluations of continuous
functions and no estimate on a singular boundary term is needed.
-/
noncomputable section
namespace MathLab.Window
open Filter MeasureTheory Set intervalIntegral Real
open scoped Topology

variable {a b k : ℝ} {H D : ℝ → ℝ}

private theorem tangent_slope {c x : ℝ} (hc : cos (k*(x-c)) ≠ 0) :
    HasDerivAt (fun t => k * tan (k*(t-c))) (k^2 + (k * tan (k*(x-c)))^2) x := by
  have ht : 1 / cos (k*(x-c)) ^ 2 = 1 + tan (k*(x-c)) ^ 2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith [sin_sq_add_cos_sq (k*(x-c))]
  have hh := ((Real.hasDerivAt_tan hc).comp x
    (((hasDerivAt_id' x).sub_const c).const_mul k)).const_mul k
  rw [ht] at hh
  rw [show k^2 + (k * tan (k*(x-c)))^2 =
    k * ((1 + tan (k*(x-c)) ^ 2) * (k*1)) by ring]
  exact hh

private theorem dirichlet_lt (hab : a ≤ b) (ha : H a = 0) (hb : H b = 0)
    (hH : ∀ x, HasDerivAt H (D x) x) (hD : Continuous D)
    (hk : 0 < k) (hl : k * (b-a) < π) :
    k^2 * (∫ x in a..b, H x ^ 2) ≤ ∫ x in a..b, D x ^ 2 := by
  let c := (a+b)/2
  let v := fun x => k * tan (k*(x-c))
  have hs : ∀ x ∈ uIcc a b, HasDerivAt v (k^2 + v x ^ 2) x := by
    rw [uIcc_of_le hab]
    intro x hx
    apply tangent_slope
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    dsimp [c]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.1 hk.le]
    · linarith [mul_le_mul_of_nonneg_left hx.2 hk.le]
  have hv : ContinuousOn v (uIcc a b) :=
    continuousOn_of_forall_continuousAt fun x hx => (hs x hx).continuousAt
  have hc : Continuous H :=
    continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  let R := fun x => (k^2 + v x ^ 2) * H x ^ 2 + v x * (2 * H x * D x)
  have hr : ∀ x ∈ uIcc a b, HasDerivAt (fun t => v t * H t ^ 2) (R x) x := by
    intro x hx
    have hh := (hs x hx).fun_mul ((hH x).fun_pow 2)
    norm_num at hh
    exact hh
  have hr' : ContinuousOn R (uIcc a b) := by
    unfold R
    fun_prop
  have hz : (∫ x in a..b, R x) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt hr hr'.intervalIntegrable, ha, hb]
    ring
  have hc₁ : Continuous (fun x => k^2 * H x ^ 2) := by fun_prop
  have hc₂ : Continuous (fun x => D x ^ 2) := by fun_prop
  have hi := hc₂.intervalIntegrable (μ := volume) a b
  have hi' := hr'.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_const_mul, ← add_zero (∫ x in a..b, D x ^ 2),
    ← hz, ← intervalIntegral.integral_add hi hi']
  apply intervalIntegral.integral_mono_on hab (hc₁.intervalIntegrable _ _) (hi.add hi')
  intro x _
  dsimp only [R]
  nlinarith only [sq_nonneg (D x + v x * H x)]

/-- The sharp constant for a string fixed at both ends. -/
theorem dirichlet (hab : a < b) (ha : H a = 0) (hb : H b = 0)
    (hH : ∀ x, HasDerivAt H (D x) x) (hD : Continuous D) :
    (π/(b-a))^2 * (∫ x in a..b, H x ^ 2) ≤ ∫ x in a..b, D x ^ 2 := by
  let p := π/(b-a)
  have hpos : 0 < p := div_pos Real.pi_pos (sub_pos.mpr hab)
  have hlim : Tendsto (fun s : ℝ => s^2 * (∫ x in a..b, H x ^ 2)) (𝓝[<] p)
      (𝓝 (p^2 * (∫ x in a..b, H x ^ 2))) :=
    (show Continuous (fun s : ℝ => s^2 * (∫ x in a..b, H x ^ 2)) by fun_prop).continuousWithinAt
  apply le_of_tendsto hlim
  have hlow : ∀ᶠ s in 𝓝[<] p, 0 < s :=
    (eventually_gt_nhds hpos).filter_mono nhdsWithin_le_nhds
  have hupp : ∀ᶠ s in 𝓝[<] p, s < p := self_mem_nhdsWithin
  filter_upwards [hlow, hupp] with s hs hp
  exact dirichlet_lt hab.le ha hb hH hD hs ((lt_div_iff₀ (sub_pos.mpr hab)).mp hp)

end MathLab.Window

