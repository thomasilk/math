import LCM.Comparison
import Robin1984.GRH.LandauFrontier
import Robin1984.GRH.PositiveMellinMeasure

/-!
Follow the positive Mellin measure method of Jonas Whidden's Robin1984
(GRH/SmoothedCriterion.lean). Here the test has a different kernel.
We keep it as a multiplier, since dividing by it would introduce
singularities along the vertical line through one.
-/
noncomputable section
namespace LCM
open RiemannZeta Set Filter MeasureTheory ProbabilityTheory Robin1984.GRH
open scoped Topology


def mass (p : Test) : Measure ℝ := positiveMellinMeasure (comparison p) 1 0

def transform (p : Test) (s : ℂ) := complexMGF Real.log (mass p) (-s)

def domain (p : Test) := interior (integrableExpSet Real.log (mass p))

def joint (p : Test) := {s : ℂ | s ∈ plane p ∧ (-s).re ∈ domain p}

def valid (p : Test) := ∀ x : ℝ, 1 < x → p.weight * deficit x ≤ p.scale * x^p.rate

theorem valid.nonnegative {p : Test} (h : valid p) (x : ℝ) (hx : 1 < x) :
    0 ≤ comparison p x := sub_nonneg.mpr (h x hx)

theorem valid.start {p : Test} {t : ℝ} (h : valid p) (ht : t < -1) : t ∈ domain p := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Iio_mem_nhds ht] with r hr
  have hs : 1 < (-(r:ℂ)).re := by
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact lt_neg_of_lt_neg hr
  apply (mem_integrableExpSet_positiveMellinMeasure_iff (comparison_measurable p)
    (le_refl 1) h.nonnegative 0 r).2
  have hint := (comparison_transform p hs).1.re
  refine IntegrableOn.congr_fun hint ?_ measurableSet_Ioi
  intro x hx
  have hx0 : 0 ≤ x := zero_le_one.trans (le_of_lt hx)
  change (((comparison p x : ℂ) * (x:ℂ)^(- -(r:ℂ) - 1)).re) =
    comparison p x * x^(r - 0 - 1)
  rw [sub_zero, neg_neg, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hx0, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem valid.begin {p : Test} (h : valid p) {s : ℂ} (hs : 1 < s.re) :
    transform p s = regular p s - factor p s * (deriv poleFactor s / poleFactor s) := by
  unfold transform mass
  rw [complexMGF_log_positiveMellinMeasure (comparison_measurable p) (le_refl 1)
    h.nonnegative 0 (-s), Complex.ofReal_zero]
  simp_rw [sub_zero]
  exact (comparison_transform p hs).2

theorem joint_connected (p : Test) : IsPreconnected (joint p) := by
  have hc : Convex ℝ (plane p) := (convex_Ioi p.rate).linear_preimage Complex.reLm
  change IsPreconnected (plane p ∩ (-Complex.reLm) ⁻¹' domain p)
  exact (hc.inter (convex_integrableExpSet.interior.linear_preimage (-Complex.reLm))).isPreconnected

theorem valid.base {p : Test} (h : valid p) : (2:ℂ) ∈ joint p := by
  refine ⟨?_, h.start ?_⟩
  · change p.rate < (2:ℂ).re
    norm_num
    linarith [p.upper]
  · norm_num

theorem transform_analytic {p : Test} {s : ℂ} (hs : s ∈ joint p) :
    AnalyticAt ℂ (transform p) s :=
  (analyticAt_complexMGF hs.2).comp analyticAt_id.neg

/-- Multiply by the pole-cleared zeta before analytic continuation. -/
theorem valid.identity {p : Test} (h : valid p) {s : ℂ} (hs : s ∈ joint p) :
    poleFactor s * (regular p s - transform p s) = factor p s * deriv poleFactor s := by
  let L : ℂ → ℂ := poleFactor * (regular p - transform p)
  let R : ℂ → ℂ := factor p * deriv poleFactor
  have hl : AnalyticOnNhd ℂ L (joint p) := fun z hz =>
    (poleFactor_differentiable.analyticAt z).mul
      ((regular_analytic p z hz.1).sub (transform_analytic hz))
  have hr : AnalyticOnNhd ℂ R (joint p) := fun z hz =>
    (factor_analytic p z hz.1).mul (poleFactor_differentiable.analyticAt z).deriv
  have ht : L =ᶠ[𝓝 (2:ℂ)] R := by
    have hu : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hu] with z hz
    change poleFactor z * (regular p z - transform p z) = factor p z * deriv poleFactor z
    have hz' : 1 < z.re := hz
    rw [h.begin hz', sub_sub_cancel]
    field_simp [pole_nonzero hz'.le]
  exact hl.eqOn_of_preconnected_of_eventuallyEq hr (joint_connected p) h.base ht hs

end LCM
