import MathLab.CosineBump
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
There is no uniqueness for the scalar differential equation at ±1.
Solutions may wait. The time taken while strictly between ±1 is fixed.
We show that this describes all solutions with both endpoints specified.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real Filter

variable {U : ℝ → ℝ} {k c x : ℝ}

structure Journey (k : ℝ) (U : ℝ → ℝ) : Prop where
  positive : 0 < k
  cont : Continuous U
  left : U lo = -1
  right : U hi = 1
  ode : ∀ x ∈ Icc lo hi, HasDerivAt U (k * √(1 - U x ^ 2)) x

namespace Journey

theorem mono (h : Journey k U) : MonotoneOn U (Icc lo hi) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.cont.continuousOn
  · intro y hy
    exact (h.ode y (interior_subset hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [(h.ode y (interior_subset hy)).deriv]
    exact mul_nonneg h.positive.le (sqrt_nonneg _)

theorem onto (h : Journey k U) : Icc (-1:ℝ) 1 ⊆ U '' Icc lo hi := by
  have he := intermediate_value_Icc lo_lt_hi.le h.cont.continuousOn
  rwa [h.left, h.right] at he

theorem bounds (h : Journey k U) (hx : x ∈ Icc lo hi) : U x ∈ Icc (-1:ℝ) 1 := by
  have ha := h.mono ⟨le_rfl, lo_lt_hi.le⟩ hx hx.1
  have hb := h.mono hx ⟨lo_lt_hi.le, le_rfl⟩ hx.2
  rw [h.left] at ha
  rw [h.right] at hb
  exact ⟨ha, hb⟩

theorem angle_has (h : Journey k U) (hx : x ∈ Icc lo hi) (hv : U x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (arcsin ∘ U) k x := by
  have hn : √(1 - U x ^ 2) ≠ 0 :=
    sqrt_ne_zero'.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr hv)))
  apply ((hasDerivAt_arcsin hv.1.ne' hv.2.ne).comp x (h.ode x hx)).congr_deriv
  field_simp

theorem travel (h : Journey k U) (hc : c ∈ Icc lo hi) (h0 : U c = 0)
    (hx : x ∈ Icc lo hi) (hv : U x ∈ Ioo (-1:ℝ) 1) :
    arcsin (U x) = k * (x-c) := by
  have hs := uIcc_subset_Icc hc hx
  have hv0 : U c ∈ Ioo (-1:ℝ) 1 := by rw [h0]; exact ⟨by norm_num, by norm_num⟩
  have hd : ∀ y ∈ uIcc c x, HasDerivAt (arcsin ∘ U) k y := by
    intro y hy
    exact h.angle_has (hs hy) (ordConnected_Ioo.uIcc_subset hv0 hv
      ((h.mono.mono hs).mapsTo_uIcc hy))
  have he := integral_eq_sub_of_hasDerivAt (f' := fun _ => k) hd
    (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, Function.comp_apply, Function.comp_apply,
    h0, arcsin_zero, sub_zero, mul_comm] at he
  exact he.symm

theorem before (h : Journey k U) (hc : c ∈ Icc lo hi) (h0 : U c = 0)
    (hx : x ∈ Icc lo hi) (hmin : U x = -1) :
    k * (x-c) ≤ -(π/2) := by
  have hi' : Ioo (-1:ℝ) 1 ⊆ {z | k * (x-c) ≤ arcsin z} := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := h.onto (Ioo_subset_Icc_self hz)
    change k * (x-c) ≤ arcsin (U y)
    rw [h.travel hc h0 hy hz]
    have hxy := h.mono.reflect_lt hx hy (hmin ▸ hz.1)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxy.le c) h.positive.le
  have he := closure_minimal hi' (isClosed_le continuous_const continuous_arcsin)
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at he
  rw [← Real.arcsin_neg_one]
  exact he ⟨le_rfl, by norm_num⟩

theorem after (h : Journey k U) (hc : c ∈ Icc lo hi) (h0 : U c = 0)
    (hx : x ∈ Icc lo hi) (hmax : U x = 1) :
    π/2 ≤ k * (x-c) := by
  have hi' : Ioo (-1:ℝ) 1 ⊆ {z | arcsin z ≤ k * (x-c)} := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := h.onto (Ioo_subset_Icc_self hz)
    change arcsin (U y) ≤ k * (x-c)
    rw [h.travel hc h0 hy hz]
    have hyx := h.mono.reflect_lt hy hx (hmax ▸ hz.2)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hyx.le c) h.positive.le
  have he := closure_minimal hi' (isClosed_le continuous_arcsin continuous_const)
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at he
  rw [← Real.arcsin_one]
  exact he ⟨by norm_num, le_rfl⟩

theorem classify (h : Journey k U) :
    ∃ c, Fits k c ∧ ∀ x ∈ Icc lo hi, U x = sat (k*(x-c)) := by
  obtain ⟨c, hc, h0⟩ := h.onto (show (0:ℝ) ∈ Icc (-1:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  refine ⟨c, ⟨h.before hc h0 ⟨le_rfl, lo_lt_hi.le⟩ h.left,
    h.after hc h0 ⟨lo_lt_hi.le, le_rfl⟩ h.right⟩, ?_⟩
  intro x hx
  have hv := h.bounds hx
  rcases hv.1.eq_or_lt with he | ha
  · exact he.symm.trans (sat_left (h.before hc h0 hx he.symm)).symm
  rcases hv.2.eq_or_lt with he | hb
  · exact he.trans (sat_right (h.after hc h0 hx he)).symm
  rw [← h.travel hc h0 hx ⟨ha, hb⟩,
    sat_mid ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩, sin_arcsin' hv]

end Journey
end MathLab.Window

