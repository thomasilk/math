import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Robin1984.Mathlib.Probability.Moments.MGFAnalyticContinuation

/-!
## Provenance

- Classification: **Standard mathematical formalization**.
- Mathematical source: Landau's real convergence-abscissa argument for a nonnegative transform.
- Formalization note: The continuation branch uses the repository's analytic crossing theorem, and the real pole branch uses the sign of the residue.
- PROVENANCE-END
-/

/-!
# Landau's convergence argument with a signed real singularity

A nonnegative transform can cross an apparent finite convergence
frontier if its comparison is analytic there or is eventually negative
on the convergent side. The latter includes a pole with negative
scaled limit and logarithmic divergences with the same sign.
-/

open Filter MeasureTheory ProbabilityTheory Set

namespace Robin1984.GRH

/-- The comparison can cross a real convergence frontier if it extends
analytically there or is eventually negative on the convergent side.
The second branch also handles signed logarithmic singularities. -/
theorem mem_expDomain_below_of_analytic_or_eventually_negative
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega}
    (hMeasurable : Measurable X)
    (hSupported : Filter.Eventually (fun w => 0 <= X w) (ae mu))
    (hStart : Set.Nonempty (integrableExpSet X mu))
    (H : Real -> Real) (target : Real)
    (hAgreement : forall a : Real, Membership.mem (interior (integrableExpSet X mu)) a ->
      a < target -> mgf X mu a = H a)
    (hBoundary : forall b : Real, b < target ->
      Or (AnalyticAt Real H b)
        (Filter.Eventually (fun a => H a < 0) (nhdsWithin b (Iio b))))
    {t : Real} (ht : t < target) :
    Membership.mem (integrableExpSet X mu) t := by
  classical
  let domain := integrableExpSet X mu
  have downwards {a b : Real} (hab : a <= b) (hb : Membership.mem domain b) :
      Membership.mem domain a := by
    change Integrable (fun w => Real.exp (b * X w)) mu at hb
    change Integrable (fun w => Real.exp (a * X w)) mu
    exact hb.mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hMeasurable)).aestronglyMeasurable
      (hSupported.mono (fun w hw => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hw)))
  change Membership.mem domain t
  by_contra hMissing
  have hUpper (b : Real) (hb : Membership.mem domain b) : b <= t :=
    le_of_not_gt (fun h => hMissing (downwards h.le hb))
  have hBounded : BddAbove domain := Exists.intro t (fun _ hb => hUpper _ hb)
  let edge : Real := sSup domain
  have hEdge : edge <= t := csSup_le hStart hUpper
  have hInterior (a : Real) (ha : a < edge) : Membership.mem (interior domain) a := by
    have hSome : exists b : Real, And (Membership.mem domain b) (a < b) := by
      by_contra hNone
      have hSmaller (x : Real) (hx : Membership.mem domain x) : x <= a :=
        le_of_not_gt (fun h => hNone (Exists.intro x (And.intro hx h)))
      exact (not_le_of_gt ha) (csSup_le hStart hSmaller)
    choose b hb using hSome
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (Iio_mem_nhds hb.2) (fun _ hw => downwards hw.le hb.1)
  cases hBoundary edge (hEdge.trans_lt ht) with
  | inl hAnalytic =>
      choose b hb using exists_integrableExpSet_gt_of_analyticContinuationAt
        hSupported hInterior hAnalytic
        (fun a ha => hAgreement a (hInterior a ha) (ha.trans (hEdge.trans_lt ht)))
      exact (not_lt_of_ge (le_csSup hBounded hb.2)) hb.1
  | inr hSingular =>
      have hLeft : Filter.Eventually (fun a => a < edge) (nhdsWithin edge (Iio edge)) :=
        self_mem_nhdsWithin
      have hNonneg : Filter.Eventually (fun a => 0 <= H a)
          (nhdsWithin edge (Iio edge)) :=
        hLeft.mono (fun a ha => by
          rw [<- hAgreement a (hInterior a ha) (ha.trans (hEdge.trans_lt ht))]
          exact mgf_nonneg)
      exact (hSingular.and hNonneg).exists.elim (fun _ h => not_lt_of_ge h.2 h.1)

/-- A negative scaled limit gives the eventual negativity required at a
nonanalytic real frontier. -/
theorem mem_expDomain_below_of_analytic_or_negativeResidue
    {Omega : Type*} [MeasurableSpace Omega]
    {X : Omega -> Real} {mu : Measure Omega}
    (hMeasurable : Measurable X)
    (hSupported : Filter.Eventually (fun w => 0 <= X w) (ae mu))
    (hStart : Set.Nonempty (integrableExpSet X mu))
    (H : Real -> Real) (target : Real)
    (hAgreement : forall a : Real, Membership.mem (interior (integrableExpSet X mu)) a ->
      a < target -> mgf X mu a = H a)
    (hBoundary : forall b : Real, b < target ->
      Or (AnalyticAt Real H b)
        (exists residue : Real, And (residue < 0)
          (Tendsto (fun a => (b - a) * H a) (nhdsWithin b (Iio b)) (nhds residue))))
    {t : Real} (ht : t < target) :
    Membership.mem (integrableExpSet X mu) t := by
  apply mem_expDomain_below_of_analytic_or_eventually_negative
    hMeasurable hSupported hStart H target hAgreement _ ht
  intro b hb
  cases hBoundary b hb with
  | inl hAnalytic => exact Or.inl hAnalytic
  | inr hSingular =>
      right
      choose residue hResidue using hSingular
      have hLeft : Filter.Eventually (fun a => a < b) (nhdsWithin b (Iio b)) :=
        self_mem_nhdsWithin
      have hScaled : Filter.Eventually (fun a => (b - a) * H a < 0)
          (nhdsWithin b (Iio b)) :=
        hResidue.2.eventually (Iio_mem_nhds hResidue.1)
      exact (hScaled.and hLeft).mono (fun a h =>
        lt_of_not_ge (fun hnonneg =>
          not_lt_of_ge (mul_nonneg (sub_nonneg.mpr h.2.le) hnonneg) h.1))

/-- A positive multiple of the log distance to a real left-hand
frontier dominates any fixed upper bound on the regular term. -/
theorem eventually_negative_of_logDistance_upper {H : Real -> Real} {b k B : Real}
    (hk : 0 < k)
    (hUpper : Filter.Eventually (fun a => H a <= k * Real.log (b - a) + B)
      (nhdsWithin b (Iio b))) :
    Filter.Eventually (fun a => H a < 0) (nhdsWithin b (Iio b)) := by
  let level : Real := -(B + 1) / k
  let delta : Real := Real.exp level
  have hDelta : 0 < delta := Real.exp_pos _
  have hNear' : Filter.Eventually (fun a => b - delta < a) (nhds b) :=
    Ioi_mem_nhds (sub_lt_self b hDelta)
  have hNear := hNear'.filter_mono
    (nhdsWithin_le_nhds : nhdsWithin b (Iio b) <= nhds b)
  have hLeft : Filter.Eventually (fun a => a < b) (nhdsWithin b (Iio b)) :=
    self_mem_nhdsWithin
  have hmul : k * level = -(B + 1) := by
    dsimp [level]
    field_simp [hk.ne']
  exact (hLeft.and (hNear.and hUpper)).mono (fun a ha => by
    have hDist : 0 < b - a := sub_pos.mpr ha.1
    have hSmall : b - a < delta := by linarith only [ha.2.1]
    have hLog : Real.log (b - a) < level := by
      have h := Real.log_lt_log hDist hSmall
      simpa only [delta, Real.log_exp] using h
    have hProd := mul_lt_mul_of_pos_left hLog hk
    rw [hmul] at hProd
    linarith only [ha.2.2, hProd])

/-- A nonnegative Dirichlet series crosses a finite real boundary where it
agrees on the convergent side with a real-analytic function. The coefficient
`b n` belongs to the integer `n + 1`. The counting-measure transform has
nonnegative log frequencies, so the analytic crossing argument applies. -/
theorem exists_summable_dirichlet_left_of_analyticAt
    (b : Nat -> Real) (hb : forall n : Nat, 0 <= b n) (sigma : Real) (H : Real -> Real)
    (hConv : forall s : Real, sigma < s ->
      Summable (fun n : Nat => b n * ((n + 1 : Nat) : Real) ^ (-s)))
    (hAnalytic : AnalyticAt Real H sigma)
    (hEq : forall s : Real, sigma < s ->
      tsum (fun n : Nat => b n * ((n + 1 : Nat) : Real) ^ (-s)) = H s) :
    exists s : Real, And (s < sigma)
      (Summable (fun n : Nat => b n * ((n + 1 : Nat) : Real) ^ (-s))) := by
  let X (n : Nat) := Real.log ((n + 1 : Nat) : Real)
  let w (n : Nat) : NNReal := Subtype.mk (b n) (hb n)
  let mu : Measure Nat := Measure.count.withDensity (fun n => (w n : ENNReal))
  let A (u : Real) (n : Nat) := b n * Real.exp (u * X n)
  have hW : Measurable w := measurable_of_countable _
  have hA (u : Real) (n : Nat) : 0 <= A u n := mul_nonneg (hb n) (Real.exp_pos _).le
  have hNorm (u : Real) : (fun n => norm (A u n)) = A u := by
    funext n
    exact Real.norm_of_nonneg (hA u n)
  have hPow (s : Real) :
      (fun n : Nat => b n * ((n + 1 : Nat) : Real) ^ (-s)) = A (-s) := by
    funext n
    have hn : 0 < ((n + 1 : Nat) : Real) := by positivity
    simp only [A, X, Real.rpow_def_of_pos hn]
    rw [mul_comm (Real.log ((n + 1 : Nat) : Real))]
  have hSupported : Filter.Eventually (fun n => 0 <= X n) (ae mu) := by
    apply ae_of_all
    intro n
    exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hDomain (u : Real) :
      Membership.mem (integrableExpSet X mu) u <-> Summable (A u) := by
    change Integrable (fun n : Nat => Real.exp (u * X n)) mu <-> Summable (A u)
    dsimp only [mu]
    rw [integrable_withDensity_iff_integrable_smul hW]
    change Integrable (A u) Measure.count <-> Summable (A u)
    rw [integrable_count_iff, hNorm u]
  have hMgf (u : Real) : mgf X mu u = tsum (A u) := by
    unfold mgf
    dsimp only [mu]
    rw [integral_withDensity_eq_integral_smul hW]
    change integral Measure.count (A u) = tsum (A u)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hA u))
      (measurable_of_countable (A u)).aestronglyMeasurable]
    rw [lintegral_count, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hA u _)]
  have hBelow (u : Real) (hu : u < -sigma) :
      Membership.mem (interior (integrableExpSet X mu)) u := by
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (Iio_mem_nhds hu) ?_
    intro v hv
    have hv' : v < -sigma := hv
    apply (hDomain v).mpr
    have hs := hConv (-v) (by linarith)
    rw [hPow, neg_neg] at hs
    exact hs
  have hNeg : AnalyticAt Real (fun u : Real => -u) (-sigma) := analyticAt_id.neg
  have hAt : AnalyticAt Real (fun u : Real => H (-u)) (-sigma) := by
    have hH : AnalyticAt Real H (-(-sigma)) := by simpa only [neg_neg] using hAnalytic
    exact hH.comp hNeg
  have hAgree (u : Real) (hu : u < -sigma) : mgf X mu u = H (-u) := by
    have h := hEq (-u) (by linarith)
    rw [hPow, neg_neg] at h
    exact (hMgf u).trans h
  choose u hu using exists_integrableExpSet_gt_of_analyticContinuationAt
    hSupported hBelow hAt hAgree
  refine Exists.intro (-u) (And.intro (by linarith only [hu.1]) ?_)
  rw [hPow, neg_neg]
  exact (hDomain u).mp hu.2

end Robin1984.GRH
