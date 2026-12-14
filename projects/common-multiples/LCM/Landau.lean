import LCM.Moments

/-!
Whidden's moment-generating-function version of Landau's principle
lets the integral converge farther than any proposed real frontier.
There is no singularity along the real ray because the pole-cleared
zeta function never vanishes there.
-/
noncomputable section
namespace LCM
open RiemannZeta Set Filter MeasureTheory ProbabilityTheory Robin1984.GRH
open scoped Topology


def continuation (p : Test) (s : ℂ) :=
  regular p s - factor p s * (deriv poleFactor s / poleFactor s)

def realValue (p : Test) (t : ℝ) := (continuation p (-(t:ℂ))).re

theorem real_region (p : Test) {t : ℝ} (ht : t < -p.rate) : -(t:ℂ) ∈ plane p := by
  change p.rate < (-(t:ℂ)).re
  simp only [Complex.neg_re, Complex.ofReal_re]
  linarith

theorem real_poleFactor (p : Test) {t : ℝ} (ht : t < -p.rate) : poleFactor (-(t:ℂ)) ≠ 0 := by
  rw [← Complex.ofReal_neg]
  exact poleFactor_ne_zero_of_pos_real (by linarith [p.lower])

theorem real_analytic (p : Test) {t : ℝ} (ht : t < -p.rate) : AnalyticAt ℝ (realValue p) t := by
  have hr := real_region p ht
  have hp := poleFactor_differentiable.analyticAt (-(t:ℂ))
  have hg : AnalyticAt ℂ (continuation p) (-(t:ℂ)) :=
    (regular_analytic p _ hr).sub ((factor_analytic p _ hr).mul
      (hp.deriv.div hp (real_poleFactor p ht)))
  have hj : AnalyticAt ℝ (fun x : ℝ => -(x:ℂ)) t := (Complex.ofRealCLM.analyticAt t).neg
  have hk : AnalyticAt ℝ (continuation p) (-(t:ℂ)) := hg.restrictScalars
  have ha : AnalyticAt ℝ (fun x : ℝ => continuation p (-(x:ℂ))) t :=
    hk.comp (f := fun x : ℝ => -(x:ℂ)) hj
  exact (Complex.reCLM.analyticAt _).comp (f := fun x : ℝ => continuation p (-(x:ℂ))) ha

theorem valid.agreement {p : Test} (h : valid p) (t : ℝ) (hd : t ∈ domain p)
    (ht : t < -p.rate) : mgf Real.log (mass p) t = realValue p t := by
  have hj : -(t:ℂ) ∈ joint p := ⟨real_region p ht, by simpa using hd⟩
  have hn := real_poleFactor p ht
  have hi := h.identity hj
  have he : transform p (-(t:ℂ)) = continuation p (-(t:ℂ)) := by
    unfold continuation
    have hm : regular p (-(t:ℂ)) - transform p (-(t:ℂ)) =
        factor p (-(t:ℂ)) * (deriv poleFactor (-(t:ℂ)) / poleFactor (-(t:ℂ))) := by
      rw [← mul_div_assoc, eq_div_iff hn, mul_comm]
      exact hi
    rw [← hm, sub_sub_cancel]
  simpa only [realValue, transform, neg_neg, re_complexMGF_ofReal] using congrArg Complex.re he

theorem valid.extend {p : Test} (h : valid p) {t : ℝ} (ht : t < -p.rate) :
    t ∈ integrableExpSet Real.log (mass p) := by
  have hp : ∀ᵐ x ∂mass p, 0 ≤ Real.log x :=
    ae_nonneg_log_positiveMellinMeasure (comparison p) (le_refl 1) 0
  have hs : (integrableExpSet Real.log (mass p)).Nonempty :=
    ⟨-2, interior_subset (h.start (by norm_num))⟩
  exact mem_expDomain_below_of_analytic_or_eventually_negative
    Real.measurable_log hp hs (realValue p) (-p.rate) h.agreement
    (fun _ hb => Or.inl (real_analytic p hb)) ht

theorem valid.right {p : Test} (h : valid p) {s : ℂ} (hs : s ∈ plane p) : s ∈ joint p := by
  refine ⟨hs, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hr : (-s).re < -p.rate := by rw [Complex.neg_re]; exact neg_lt_neg hs
  filter_upwards [Iio_mem_nhds hr] with t ht
  exact h.extend ht

end LCM
