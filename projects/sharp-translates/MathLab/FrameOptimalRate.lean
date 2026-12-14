import MathLab.FrameBalance

/-! The smaller of the two roots, written without subtracting nearly equal numbers. -/
noncomputable section
namespace MathLab.Fill
open Real

def rate (a c m : ℝ) : ℝ :=
  let v := m-a^2
  2*c^2/(v+2*a*c+sqrt (v*(v+4*c*(a-c))))

/-- The admissibility conditions with equality in the last one. -/
theorem sharp_rate {a c m : ℝ} (hc : 0 < c) (hle : c ≤ a) (hm : a^2 < m) :
    AdmissibleRate a c m (rate a c m) ∧
    rate a c m * (1-rate a c m) * (m-a^2) = (c-rate a c m*a)^2 := by
  let v := m-a^2
  have ha := hc.trans_le hle
  have hv : 0 < v := sub_pos.mpr hm
  let u := sqrt (v*(v+4*c*(a-c)))
  let d := v+2*a*c+u
  have hu : 0 ≤ u := sqrt_nonneg _
  have hd : 0 < d := by unfold d; positivity
  have hs : u^2 = v*(v+4*c*(a-c)) := sq_sqrt (mul_nonneg hv.le
    (add_nonneg hv.le (mul_nonneg (by positivity) (sub_nonneg.mpr hle))))
  have he : rate a c m = 2*c^2/d := rfl
  have hr : 0 < rate a c m := by rw [he]; positivity
  have hlt : rate a c m*a < c := by
    rw [he, div_mul_eq_mul_div, div_lt_iff₀ hd]
    unfold d
    linarith only [mul_pos hc hv, mul_nonneg hc.le hu]
  have hr' : rate a c m < 1 := by
    apply lt_of_mul_lt_mul_right _ ha.le
    simpa using hlt.trans_le hle
  have hr'' : rate a c m * (1-rate a c m) * (m-a^2) = (c-rate a c m*a)^2 := by
    rw [he, ← show v = m-a^2 from rfl]
    field_simp
    unfold d
    linarith only [hs]
  exact ⟨⟨hc,hle,hr,hr',hlt,hr''.le⟩,hr''⟩

end MathLab.Fill
