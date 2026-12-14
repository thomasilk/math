module

public import MathLab.WaveAxis
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Mass and dilation of a cross section. The strict cutoff includes power zero
without any convention about a zeroth power on the boundary. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open MeasureTheory Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ball_int {G : Type} [NormedAddCommGroup G] {f : E → G} (h : Continuous f) :
    IntegrableOn f (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) h.continuousOn).mono_set
    ball_subset_closedBall

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem on_ball (y : E) : y ∈ ball (0:E) 1 ↔ ‖y‖^2 < 1 := by
  rw [mem_ball,dist_zero_right,sq_lt_one_iff_abs_lt_one,abs_of_nonneg (norm_nonneg _)]

def mass (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) : ℝ :=
  ∫ y in ball (0:E) 1, (1-‖y‖^2)^k

theorem mass_pos (k : ℕ) : 0 < mass E k := by
  have hp : ∀ y ∈ ball (0:E) 1, 0 < (1-‖y‖^2)^k :=
    fun y hy => pow_pos (sub_pos.mpr ((on_ball y).mp hy)) k
  unfold mass
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (ball_int (by fun_prop))).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy using (hp y hy).le
  · refine (measure_ball_pos volume (0:E) zero_lt_one).trans_le (measure_mono ?_)
    exact fun y hy => ⟨(hp y hy).ne',hy⟩

def cap (k : ℕ) (T : ℝ) (y : E) : ℝ :=
  if ‖y‖^2 < T then (T - ‖y‖^2)^k else 0

theorem cap_one (k : ℕ) : (∫ y : E, cap k 1 y) = mass E k := by
  rw [mass,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Set.indicator,cap,on_ball]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cap_scale (k : ℕ) (r : ℝ) (hr : 0 < r) (y : E) :
    cap k (r^2) (r • y) = (r^2)^k * cap k 1 y := by
  have he : r^2 * ‖y‖^2 < r^2 ↔ ‖y‖^2 < 1 := by
    have h : 0 < r^2 := by positivity
    exact (by rw [← mul_lt_mul_iff_right₀ h (b := ‖y‖^2) (c := 1), mul_one])
  simp only [cap,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,he]
  split
  · rw [← mul_pow (r^2)]
    congr 1
    ring
  · simp

theorem cap_integral {m : ℕ} (k : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ y : Cross m, cap k T y) = T^(m+k) * mass (Cross m) k := by
  let r := Real.sqrt T
  have hr : 0 < r := Real.sqrt_pos.mpr hT
  have hs : r^2 = T := Real.sq_sqrt hT.le
  have hd := Measure.integral_comp_smul_of_nonneg (volume : Measure (Cross m))
    (cap k T) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin,pow_mul,hs,smul_eq_mul] at hd
  have hc : ∀ y : Cross m, cap k T (r • y) = T^k*cap k 1 y := by
    intro y
    simpa only [hs] using cap_scale k r hr y
  simp only [hc,integral_const_mul,cap_one] at hd
  rw [pow_add,mul_assoc,hd,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hT.ne'),one_mul]

theorem section_weight (m k : ℕ) (s : ℝ) :
    (∫ y : Cross m, cap k (1-s^2) y) =
      (Set.Ioo (-1:ℝ) 1).indicator (fun u => (1-u^2)^(m+k)*mass (Cross m) k) s := by
  have hu : s ∈ Set.Ioo (-1:ℝ) 1 ↔ s^2 < 1 :=
    (abs_lt.symm.trans (sq_lt_one_iff_abs_lt_one s).symm)
  by_cases hh : s ∈ Set.Ioo (-1:ℝ) 1
  · rw [Set.indicator_of_mem hh]
    exact cap_integral k (sub_pos.mpr (hu.mp hh))
  · rw [Set.indicator_of_notMem hh]
    have hn : 1 - s^2 ≤ 0 := sub_nonpos.mpr (not_lt.mp (mt hu.mpr hh))
    have he : ∀ y : Cross m, cap k (1-s^2) y = 0 :=
      fun y => ite_eq_right (not_lt.mpr (hn.trans (sq_nonneg ‖y‖)))
    simp only [he, integral_zero]

end MathLab.Waves

