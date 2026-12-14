import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Robin1984.Mathlib.NumberTheory.LSeries.RiemannZetaReal

/-!
The averaging factor, extended through s = 1 by the derivative.
It has no zeros in the open critical strip. Its other possible
zeros on the line Re s = 1 do not enter the real-axis argument.
-/
noncomputable section
namespace LCM
open RiemannZeta Set Filter
open scoped Topology


def region := {s : ℂ | (1/2:ℝ) < s.re}

theorem region_open : IsOpen region := isOpen_lt continuous_const Complex.continuous_re

theorem one_mem_region : (1:ℂ) ∈ region := by norm_num [region]

theorem region_ne {s : ℂ} (hs : s ∈ region) : s ≠ 0 :=
  Complex.ne_zero_of_re_pos ((show (0:ℝ) < 1/2 by norm_num).trans hs)

def power (s : ℂ) : ℂ := 2 ^ (1-s)

def kernel (s : ℂ) : ℂ := -(dslope power 1 s) / s

/-- A one-sided comparison with a prescribed power. Only ±1 is needed as weight. -/
structure Test where
  scale : ℝ
  rate : ℝ
  weight : ℝ
  lower : 1/2 ≤ rate
  upper : rate < 1
  nonzero : weight ≠ 0

def plane (p : Test) := {s : ℂ | p.rate < s.re}

theorem plane_open (p : Test) : IsOpen (plane p) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem plane_subset (p : Test) : plane p ⊆ region :=
  fun _ hs => p.lower.trans_lt hs

def factor (p : Test) (s : ℂ) := (p.weight:ℂ) * kernel s

def regular (p : Test) (s : ℂ) : ℂ :=
  p.scale / (s - p.rate) + (p.weight:ℂ) * dslope kernel 1 s

theorem power_deriv (s : ℂ) :
    HasDerivAt power ((2:ℂ)^(1-s) * Complex.log 2 * (-1)) s := by
  exact ((hasDerivAt_id' s).const_sub 1).const_cpow (Or.inl (by norm_num))

theorem kernel_analytic : AnalyticOnNhd ℂ kernel region := by
  have hp : DifferentiableOn ℂ power region := fun z _ =>
    (power_deriv z).differentiableAt.differentiableWithinAt
  have hs := (Complex.differentiableOn_dslope (region_open.mem_nhds one_mem_region)).2 hp
  exact (hs.neg.div differentiableOn_id (fun _ hz => region_ne hz)).analyticOnNhd region_open

theorem factor_analytic (p : Test) : AnalyticOnNhd ℂ (factor p) (plane p) :=
  fun z hz => analyticAt_const.mul (kernel_analytic z (plane_subset p hz))

theorem regular_analytic (p : Test) : AnalyticOnNhd ℂ (regular p) (plane p) := by
  have hs := (Complex.differentiableOn_dslope (region_open.mem_nhds one_mem_region)).2
    kernel_analytic.differentiableOn
  intro s h
  have hn : s - (p.rate:ℂ) ≠ 0 := by
    change p.rate < s.re at h
    rw [sub_ne_zero]
    rintro rfl
    simp at h
  exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hn).add
    (analyticAt_const.mul (hs.analyticOnNhd region_open s (plane_subset p h)))

theorem kernel_one : kernel 1 = (Real.log 2 : ℝ) := by
  rw [kernel, dslope_same, (power_deriv 1).deriv,
    Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
  simp

theorem kernel_eq {s : ℂ} (hs : s ≠ 1) :
    kernel s = ((2:ℂ)^(1-s) - 1)/(1-s)/s := by
  rw [kernel, dslope_of_ne _ hs, slope_def_field]
  unfold power
  rw [sub_self, Complex.cpow_zero, show (1:ℂ) - s = -(s-1) by ring, div_neg]

theorem regular_eq (p : Test) {s : ℂ} (hs : s ≠ 1) :
    regular p s = p.scale / (s-p.rate) + (p.weight:ℂ) * ((kernel s - (Real.log 2:ℝ))/(s-1)) := by
  rw [regular, dslope_of_ne _ hs, slope_def_field, kernel_one]

theorem kernel_ne {s : ℂ} (hs : s ∈ region) (hz : s.re < 1) : kernel s ≠ 0 := by
  have hn : s ≠ 1 := by rintro rfl; simp at hz
  have hh : (2:ℂ)^(1-s) ≠ 1 := by
    have hm := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) (1-s)
    norm_num only [Complex.ofReal_ofNat, Complex.sub_re, Complex.one_re] at hm
    intro he
    rw [he, norm_one] at hm
    exact (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (sub_pos.mpr hz)).ne hm
  rw [kernel_eq hn]
  exact div_ne_zero (div_ne_zero (sub_ne_zero.mpr hh) (sub_ne_zero.mpr hn.symm)) (region_ne hs)

theorem factor_ne (p : Test) {s : ℂ} (hs : s ∈ plane p) (hz : s.re < 1) : factor p s ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr p.nonzero) (kernel_ne (plane_subset p hs) hz)

theorem one_ne_of_right {s : ℂ} (hs : 1 < s.re) : s ≠ 1 := by
  rintro rfl
  simp at hs

theorem pole_nonzero {s : ℂ} (hs : 1 ≤ s.re) : poleFactor s ≠ 0 := by
  by_cases h : s = 1
  · simp [h]
  exact poleFactor_ne_zero_of_riemannZeta_ne_zero h (riemannZeta_ne_zero_of_one_le_re hs)

theorem zeta_factor {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = deriv poleFactor s / poleFactor s - 1/(s-1) := by
  have hn := one_ne_of_right hs
  have hh : riemannZeta =ᶠ[𝓝 s] fun w => poleFactor w/(w-1) := by
    filter_upwards [eventually_ne_nhds hn] with z hz
    exact eq_poleFactor_div hz
  rw [(logDeriv_congr_nhds hh).eq_of_nhds, logDeriv_fun_div (g := fun w => w-1) s (pole_nonzero hs.le)
    (sub_ne_zero.mpr hn) (poleFactor_differentiable s) (by fun_prop)]
  simp [logDeriv_apply]

end LCM
