import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Entire functions that grow slowly along some disks.

An entire function with this property has either infinitely many
zeros or is a polynomial. There is no global bound on its order in
the hypotheses. The zero-free case follows from Borel-Carathéodory
on increasingly large disks, without a factorization theorem.
-/
noncomputable section
namespace MathLab
open Complex Topology Set Filter Metric Polynomial

/-- Subexponential bounds on arbitrarily large disks. -/
def Slow (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → ∀ L : ℝ, ∃ R > L,
    ∀ z : ℂ, ‖z‖ < R → A * ‖f z‖ ≤ Real.exp (ε * R)

variable {f g : ℂ → ℂ}

/-- Integrate the logarithmic derivative on the whole plane. -/
theorem entire_log (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h 0 = 0 ∧ ∀ z, f z = f 0 * exp (h z) := by
  obtain ⟨h, hz, hh⟩ :=
    (hf.deriv.div hf hn).isExactOn_univ.with_val_at 0 0
  have he (z : ℂ) : HasDerivAt h (deriv f z / f z) z := hh z trivial
  have hd (z : ℂ) : HasDerivAt (fun w => f w * exp (-h w)) 0 z := by
    have hu := (hf z).hasDerivAt.mul (he z).neg.cexp
    convert hu using 1
    change 0 = deriv f z * exp (-h z) + f z * (exp (-h z) * -(deriv f z / f z))
    field_simp [hn z]
    ring
  refine ⟨h, fun z => (he z).differentiableAt, hz, fun z => ?_⟩
  have hc := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) z 0
  rw [hz, neg_zero, exp_zero, mul_one, exp_neg, ← div_eq_mul_inv] at hc
  exact (div_eq_iff (exp_ne_zero _)).mp hc

/-- The subexponential bounds force the entire logarithm to be constant. -/
theorem Slow.zero_free (hs : Slow f) (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0) :
    ∀ z, f z = f 0 := by
  obtain ⟨h, hh, h0, he⟩ := entire_log hf hn
  intro z
  suffices h z = 0 by rw [he z, this, exp_zero, mul_one]
  by_contra hnz
  have hpos := norm_pos_iff.mpr hnz
  let ε := ‖h z‖ / (4 * (‖z‖ + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.mpr (hn 0)
  obtain ⟨R, hR, hbound⟩ := hs ε hε ‖f 0‖⁻¹ (by positivity) (2 * ‖z‖)
  have hu : ‖z‖ < R := by linarith [norm_nonneg z]
  have hr : 0 < R := (norm_nonneg z).trans_lt hu
  have hre : MapsTo h (ball 0 R) {w | w.re ≤ ε * R} := by
    intro w hw
    have hb := hbound w (mem_ball_zero_iff.mp hw)
    rw [he w, norm_mul, norm_exp, ← mul_assoc, inv_mul_cancel₀ hf0.ne', one_mul] at hb
    exact Real.exp_le_exp.mp hb
  have ha := Complex.borelCaratheodory_zero (mul_pos hε hr) hh.differentiableOn
    hre hr (mem_ball_zero_iff.mpr hu) h0
  have hv := (le_div_iff₀ (sub_pos.mpr hu)).mp ha
  have hid : ‖h z‖ = ε * (4 * (‖z‖ + 1)) := by unfold ε; field_simp
  rw [hid] at hv
  have hw : ε * (4 * (‖z‖ + 1)) * (R - ‖z‖) > ε * (4 * (‖z‖ + 1)) * (R / 2) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  linarith [mul_pos hε hr]

/-- Dividing out a finite zero costs no growth at large distances. -/
theorem Slow.of_eventual_domination (hs : Slow f) (hg : Continuous g)
    {r : ℝ} (h : ∀ z, r ≤ ‖z‖ → ‖g z‖ ≤ ‖f z‖) : Slow g := by
  intro ε hε A hA L
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨R, hR, hb⟩ := hs ε hε A hA (max L (A*C/ε))
  refine ⟨R, (le_max_left _ _).trans_lt hR, fun z hz => ?_⟩
  rcases le_total r ‖z‖ with hr | hr
  · exact (mul_le_mul_of_nonneg_left (h z hr) hA.le).trans (hb z hz)
  · have hc := hC z (mem_closedBall_zero_iff.mpr hr)
    have hlt := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)
    have he := Real.add_one_le_exp (ε * R)
    linarith [mul_le_mul_of_nonneg_left hc hA.le]


/-- Remove the whole zero at a point in one step, including its multiplicity. -/
theorem remove_zero (hf : Differentiable ℂ f) (hn : f ≠ 0) (a : ℂ) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g a ≠ 0 ∧
      ∀ z, f z = (z - a)^m * g z := by
  classical
  have ht : analyticOrderAt f a ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero a hf.analyticAt).mp hn
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht
  obtain ⟨u, hu, ha, he⟩ := (hf.analyticAt a).analyticOrderAt_eq_natCast.mp hm.symm
  let g := fun z => if z = a then u a else f z / (z-a)^m
  have hga : g a = u a := by simp [g]
  have hge (z : ℂ) (hz : z ≠ a) : g z = f z / (z-a)^m := by simp [g, hz]
  have hpow (z : ℂ) (hz : z ≠ a) : (z-a)^m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hz)
  refine ⟨m, g, ?_, hga ▸ ha, ?_⟩
  · intro z
    by_cases hz : z = a
    · subst z
      apply hu.differentiableAt.congr_of_eventuallyEq
      filter_upwards [he] with w hw
      by_cases hw' : w = a
      · exact hw' ▸ hga
      · rw [hge w hw', hw, smul_eq_mul, mul_div_cancel_left₀ _ (hpow w hw')]
    · have hq : DifferentiableAt ℂ (fun w => f w / (w-a)^m) z :=
        (hf z).div (((differentiableAt_id.sub_const a).pow m)) (hpow z hz)
      apply hq.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact hge w hw
  · intro z
    by_cases hz : z = a
    · subst z
      rw [hga]
      exact he.self_of_nhds
    · rw [hge z hz, mul_div_cancel₀ _ (hpow z hz)]

theorem Slow.polynomial_of_cover (hs : Slow f) (hf : Differentiable ℂ f)
    {s : Set ℂ} (hfin : s.Finite) (hcover : ∀ z, f z = 0 → z ∈ s) :
    ∃ P : ℂ[X], ∀ z, f z = P.eval z := by
  classical
  induction s, hfin using Set.Finite.induction_on generalizing f with
  | empty =>
    have hn (z : ℂ) : f z ≠ 0 := fun hz => hcover z hz
    exact ⟨C (f 0), fun z => by rw [eval_C, hs.zero_free hf hn z]⟩
  | @insert a s _ _ ih =>
    by_cases hn : f = 0
    · exact ⟨0, by simp [hn]⟩
    obtain ⟨m, g, hg, ha, he⟩ := remove_zero hf hn a
    have hg' : Slow g := by
      apply hs.of_eventual_domination hg.continuous (r := ‖a‖+1)
      intro z hz
      have ht : 1 ≤ ‖z-a‖ := by linarith [norm_sub_norm_le z a]
      rw [he z, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht)
    have hcov (z : ℂ) (hz : g z = 0) : z ∈ s := by
      have he' : f z = 0 := by rw [he z, hz, mul_zero]
      exact (mem_insert_iff.mp (hcover z he')).resolve_left (by rintro rfl; contradiction)
    obtain ⟨P, hP⟩ := ih hg' hg hcov
    exact ⟨(X - C a)^m * P, fun z => by simp [he z, hP z]⟩

/-- A dichotomy requiring growth estimates only on selected disks. -/
theorem Slow.infinite_zeros (hs : Slow f) (hf : Differentiable ℂ f)
    (ht : ¬∃ P : ℂ[X], ∀ z, f z = P.eval z) :
    {z | f z = 0}.Infinite :=
  fun hfin => ht (hs.polynomial_of_cover hf hfin (fun _ hz => hz))

end MathLab
