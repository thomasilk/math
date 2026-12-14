import MathLab.FrameInterior

/-! Optimality at fixed sample count. Every rational aspect ratio in the
feasible range is allowed, including its endpoint. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c m r w : ℝ} {p : ℚ} {t : ℕ}

theorem hard_end (H : AdmissibleRate a c m r)
    (hm : a^2 ≤ m) (ha : a ≤ 1) (hp : 0 < (p:ℝ)) (hpa : a*p = 1)
    (hw : guaranteed r c 1 p t < w) :
    hard a c m p t w := by
  have hc : c*p ≤ (1:ℝ) := (mul_le_mul_of_nonneg_right H.le hp.le).trans_eq hpa
  have hcp := mul_pos H.positive hp
  have hcp' : r < c*p := by linarith only [mul_lt_mul_of_pos_right H.slope hp,congrArg (r*·) hpa]
  have hw' : (c*p)*(1-(0:ℝ)^t) < w := by
    simpa only [guaranteed,mul_one,max_eq_right hcp'.le,div_self hcp.ne',sub_self] using hw
  have hex : ∃ s : ℚ, c*p ≤ (s:ℝ) ∧ (s:ℝ) ≤ 1 ∧ (s:ℝ)*(1-(0:ℝ)^t) < w := by
    rcases hc.eq_or_lt with he|hl
    · exact ⟨1,by simpa using he.le,by simp,by simpa only [Rat.cast_one,he] using hw'⟩
    have hg : ContinuousAt (fun v : ℝ => v*(1-(0:ℝ)^t)) (c*p) := by fun_prop
    obtain ⟨s,h₁,h₂,h₃⟩ := upper_rat ((eventually_lt_nhds hl).and
      (hg.eventually_lt continuousAt_const hw'))
    exact ⟨s,h₁.le,h₂.le,h₃⟩
  obtain ⟨s,h₁,h₂,h₃⟩ := hex
  have hp' : (1:ℝ) ≤ p := by linarith only [mul_le_of_le_one_left hp.le ha,hpa]
  have he : (1:ℝ) ≤ m*(p:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right hm (sq_nonneg (p:ℝ))
    rwa [← mul_pow,hpa,one_pow] at hh
  apply rational_model (R := s) (q := 1) (u := 1)
  rw [Rat.cast_one]
  refine ⟨hp,hcp.le.trans h₁,h₂,zero_le_one,le_rfl,zero_le_one,le_rfl,
    by linarith only [hpa],by linarith only [hp'],by linarith only [hpa,h₁],?_,?_⟩
  · linarith only [he]
  · rwa [sub_self]

theorem fixed_optimal (hc : 0 < c) (hle : c ≤ a) (ha : a ≤ 1) (hm : a^2 < m)
    (hp : 0 < (p:ℝ)) (hpa : a*p ≤ 1)
    (hw : guaranteed (rate a c m) c 1 p t < w) :
    hard a c m p t w := by
  obtain ⟨H,he⟩ := sharp_rate hc hle hm
  rcases hpa.eq_or_lt with e|h
  · exact hard_end H hm.le ha hp e hw
  · exact hard_interior H he ha hp h hw

end Stars.Two

end MathLab.Fill
