import MathLab.SlowEntire

/-!
A one-variable growth lemma needing bounds only on a sequence of disks.
No global bound on the order or the type is assumed.
-/
noncomputable section
namespace MathLab
open Complex Topology Set Filter Metric Polynomial

/-- Subquadratic logarithmic growth along arbitrarily large disks. -/
def Thin (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → ∀ L : ℝ, ∃ R > L,
    ∀ z : ℂ, ‖z‖ < R → A * ‖f z‖ ≤ Real.exp (ε * R^2)

variable {f g : ℂ → ℂ}

/-- First apply Borel-Carathéodory to the logarithm on a disk.
Then bound its second derivative on a smaller translated disk. -/
theorem Thin.second (hs : Thin f) (hn : f 0 ≠ 0)
    {h : ℂ → ℂ} (hh : Differentiable ℂ h) (h0 : h 0 = 0)
    (he : ∀ z, f z = f 0 * exp (h z)) (z : ℂ) :
    deriv (deriv h) z = 0 := by
  by_contra hnz
  let ε := ‖deriv (deriv h) z‖ / 128
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hnz) (by norm_num)
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.mpr hn
  obtain ⟨R, hR, hbound⟩ := hs ε hε ‖f 0‖⁻¹ (by positivity) (4 * ‖z‖)
  have hr : 0 < R := by linarith [norm_nonneg z]
  have hre : MapsTo h (ball 0 R) {w | w.re ≤ ε * R^2} := by
    intro w hw
    have hb := hbound w (mem_ball_zero_iff.mp hw)
    rw [he w, norm_mul, norm_exp, ← mul_assoc, inv_mul_cancel₀ hf0.ne', one_mul] at hb
    exact Real.exp_le_exp.mp hb
  have hsmall : ∀ w ∈ sphere z (R / 4), ‖h w‖ ≤ 2 * (ε * R^2) := by
    intro w hw
    have hw' : ‖w‖ ≤ R / 2 := by
      linarith [norm_sub_norm_le w z, mem_sphere_iff_norm.mp hw]
    have hu : ‖w‖ < R := by linarith
    have ha := Complex.borelCaratheodory_zero (by positivity) hh.differentiableOn
      hre hr (mem_ball_zero_iff.mpr hu) h0
    exact ha.trans ((div_le_iff₀ (sub_pos.mpr hu)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by positivity) hh.diffContOnCl hsmall
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one] at hb
  norm_num [Nat.factorial] at hb
  have hc : ‖deriv (deriv h) z‖ ≤ 64 * ε := by
    convert hb using 1
    field_simp
    ring
  unfold ε at hc
  linarith [norm_pos_iff.mpr hnz]

theorem Thin.zero_free (hs : Thin f) (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0) :
    ∃ a : ℂ, ∀ z, f z = f 0 * exp (a*z) := by
  obtain ⟨h, hh, h0, he⟩ := entire_log hf hn
  have hc (z : ℂ) := is_const_of_deriv_eq_zero hh.deriv (hs.second (hn 0) hh h0 he) z 0
  let a := deriv h 0
  have hd (z : ℂ) : HasDerivAt (fun w => h w - a * w) 0 z := by
    have h₁ := (hh z).hasDerivAt
    rw [hc z] at h₁
    have hb := h₁.sub ((hasDerivAt_id' z).const_mul a)
    rw [mul_one, show deriv h 0 = a from rfl, sub_self] at hb
    exact hb
  refine ⟨a, fun z => ?_⟩
  have hz := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
    (fun w => (hd w).deriv) z 0
  have hz' : h z = a * z := sub_eq_zero.mp (by simpa [h0] using hz)
  rw [he, hz']

theorem Thin.of_eventual_domination (hs : Thin f) (hg : Continuous g)
    {r : ℝ} (h : ∀ z, r ≤ ‖z‖ → ‖g z‖ ≤ ‖f z‖) : Thin g := by
  intro ε hε A hA L
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨R, hR, hb⟩ := hs ε hε A hA (max L (max 1 (A*C/ε)))
  refine ⟨R, (le_max_left _ _).trans_lt hR, fun z hz => ?_⟩
  rcases le_total r ‖z‖ with hr | hr
  · exact (mul_le_mul_of_nonneg_left (h z hr) hA.le).trans (hb z hz)
  · have hc := hC z (mem_closedBall_zero_iff.mpr hr)
    have hR' := (le_max_right _ _).trans_lt hR
    have hlt := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR')
    have hr1 := (le_max_left _ _).trans_lt hR'
    linarith [Real.add_one_le_exp (ε * R^2), mul_le_mul_of_nonneg_left hc hA.le,
      mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) hε.le]

/-- Finitely many zeros force a polynomial times an ordinary exponential. -/
theorem Thin.factor_of_cover (hs : Thin f) (hf : Differentiable ℂ f)
    {s : Set ℂ} (hfin : s.Finite) (hcover : ∀ z, f z = 0 → z ∈ s) :
    ∃ (P : ℂ[X]) (a : ℂ), ∀ z, f z = P.eval z * exp (a*z) := by
  classical
  induction s, hfin using Set.Finite.induction_on generalizing f with
  | empty =>
    obtain ⟨a, ha⟩ := hs.zero_free hf (fun z hz => hcover z hz)
    exact ⟨C (f 0), a, fun z => by rw [eval_C, ← ha z]⟩
  | @insert b s _ _ ih =>
    by_cases hn : f = 0
    · exact ⟨0, 0, by simp [hn]⟩
    obtain ⟨m, g, hg, hb, he⟩ := remove_zero hf hn b
    have hg' : Thin g := by
      apply hs.of_eventual_domination hg.continuous (r := ‖b‖+1)
      intro z hz
      have ht : 1 ≤ ‖z-b‖ := by linarith [norm_sub_norm_le z b]
      rw [he z, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht)
    have hcov (z : ℂ) (hz : g z = 0) : z ∈ s := by
      have he' : f z = 0 := by rw [he z, hz, mul_zero]
      exact (mem_insert_iff.mp (hcover z he')).resolve_left (by rintro rfl; contradiction)
    obtain ⟨P, a, hP⟩ := ih hg' hg hcov
    exact ⟨(X - C b)^m * P, a, fun z => by simp [he z, hP z, mul_assoc]⟩

end MathLab
