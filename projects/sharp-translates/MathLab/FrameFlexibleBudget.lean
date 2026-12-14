import MathLab.FrameFloor

/-! Round a general budget down. A single high-dimensional copy
is enough when the sampling probability saturates at one. -/
noncomputable section
namespace MathLab.Fill
open Real

theorem scale_budget {D n c r L : ℝ} (hD : 0 < D) (hn : 0 < n)
    (hc : 0 < c) (hr : 0 < r) (ha : n ≤ D*L) (hb : 2 ≤ L*c/r) :
    ∃ t : ℕ, t*n ≤ D*L ∧ (1-min 1 (c*n/(r*D)))^t ≤ exp (-(L*c/r)) := by
  let q := c*n/(r*D)
  have hq : 0 < q := by unfold q; positivity
  rcases le_or_gt 1 q with h|h
  · refine ⟨1,by simpa using ha,?_⟩
    rw [min_eq_left h,sub_self,pow_one]
    exact (exp_pos _).le
  obtain ⟨t,ht,he⟩ := floor_budget hq (by linarith) (exp_pos (L*c/r)) (by rwa [log_exp])
  rw [log_exp] at ht
  rw [exp_neg]
  refine ⟨t,?_,he⟩
  unfold q at ht
  field_simp at ht
  linarith only [ht]

end MathLab.Fill
