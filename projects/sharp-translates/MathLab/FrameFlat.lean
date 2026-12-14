import MathLab.FrameRescale

/-! When the second moment has its smallest possible value, the two
selection probabilities coincide. The active fraction may equal one. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c w : ℝ} {p s : ℚ} {t : ℕ}

theorem flat_round (ha : 0 < a) (ha' : a ≤ 1) (hp : 0 < (p:ℝ)) (hpa : a*p ≤ 1)
    (hs : 0 ≤ (s:ℝ)) (hs' : (s:ℝ) ≤ 1)
    (hd : a < (s:ℝ)*a+(a-c) ∨ (s:ℝ) = 1 ∧ a = c)
    (hw : (s:ℝ)*(1-(1-a*p)^t) < w) :
    hard a c (a^2) p t w := by
  have hh : ∀ᶠ z : ℝ in 𝓝 (a*p), (1-(s:ℝ))*z ≤ (a-c)*p := by
    rcases hd with h | ⟨h,h'⟩
    · have hcont : ContinuousAt (fun z : ℝ => (1-(s:ℝ))*z) (a*p) := by fun_prop
      have h' : (1-(s:ℝ))*(a*p) < (a-c)*p := by linarith only [mul_lt_mul_of_pos_right h hp]
      exact (hcont.eventually_lt continuousAt_const h').mono fun z hz => hz.le
    · simp [h,h']
  have hcov : ∀ᶠ z : ℝ in 𝓝 (a*p), (s:ℝ)*(1-(1-z)^t) < w := by
    have hc : ContinuousAt (fun z : ℝ => (s:ℝ)*(1-(1-z)^t)) (a*p) := by fun_prop
    exact hc.eventually_lt continuousAt_const hw
  let f := fun z : ℝ => min 1 (min (p:ℝ) z)
  have he : f (a*p) = a*p := by
    unfold f
    rw [min_eq_right (mul_le_of_le_one_left hp.le ha'),min_eq_right hpa]
  have hfc : Tendsto f (𝓝 (a*p)) (𝓝 (a*p)) :=
    by simpa only [he] using (show ContinuousAt f (a*p) by unfold f; fun_prop).tendsto
  obtain ⟨r,h₁,h₂,h₃⟩ := upper_rat (hfc.eventually (hh.and hcov))
  apply uniform_model (s := s) (q := min 1 (min p r)) ha hp hs hs'
  all_goals rw [Rat.cast_min,Rat.cast_min,Rat.cast_one]
  · exact le_min hpa (le_min (mul_le_of_le_one_left hp.le ha') h₁.le)
  · exact min_le_left ..
  · exact (min_le_right ..).trans (min_le_left ..)
  · exact h₂
  · exact h₃

theorem flat_optimal (hc : 0 < c) (hle : c ≤ a) (ha : a ≤ 1)
    (hp : 0 < (p:ℝ)) (hpa : a*p ≤ 1) (hw : c/a*(1-(1-a*p)^t) < w) :
    hard a c (a^2) p t w := by
  have ha' := hc.trans_le hle
  rcases hle.eq_or_lt with he|hl
  · apply flat_round (s := 1) ha' ha hp hpa (by simp) (by simp) (.inr ⟨by simp,he.symm⟩)
    simpa only [Rat.cast_one,he,div_self ha'.ne'] using hw
  have hf : ContinuousAt (fun z : ℝ => z*(1-(1-a*p)^t)) (c/a) := by fun_prop
  obtain ⟨s,hs,hs',hs''⟩ := upper_rat ((eventually_lt_nhds ((div_lt_one ha').mpr hl)).and
    (hf.eventually_lt continuousAt_const hw))
  exact flat_round ha' ha hp hpa ((div_pos hc ha').trans hs).le hs'.le
    (.inl (by linarith only [(div_lt_iff₀ ha').mp hs])) hs''

end Stars.Two

end MathLab.Fill
