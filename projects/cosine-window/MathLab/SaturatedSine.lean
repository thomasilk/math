import MathLab.WindowSquare

/-!
Glue a sine arc to its two constant continuations. The resulting path
is continuously differentiable, including at the join points.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real Filter
open scoped Topology
variable {x : ℝ}

def sat (x : ℝ) :=
  if x < -(π/2) then -1 else if π/2 < x then 1 else sin x

private theorem angle_gap : -(π/2) < π/2 := by linarith [Real.pi_pos]

theorem sat_mid (hx : x ∈ Icc (-(π/2)) (π/2)) : sat x = sin x :=
  by simp [sat, hx.1.not_gt, hx.2.not_gt]

theorem sat_left (hx : x ≤ -(π/2)) : sat x = -1 := by
  rcases hx.eq_or_lt with rfl | h
  · rw [sat_mid ⟨le_rfl, angle_gap.le⟩, sin_neg, sin_pi_div_two]
  · simp [sat, h]

theorem sat_right (hx : π/2 ≤ x) : sat x = 1 := by
  rcases hx.eq_or_lt with rfl | h
  · rw [sat_mid ⟨angle_gap.le, le_rfl⟩, sin_pi_div_two]
  · simp [sat, h, (angle_gap.trans h).not_gt]

theorem sat_bound (x : ℝ) : |sat x| ≤ 1 := by
  unfold sat
  split_ifs
  · norm_num
  · norm_num
  · exact abs_sin_le_one _

private theorem sat_has_left (hx : x ≤ -(π/2)) :
    HasDerivWithinAt sat (√(1 - sat x ^ 2)) (Iic (-(π/2))) x := by
  rw [sat_left hx]
  norm_num
  exact (hasDerivAt_const x (-1:ℝ)).hasDerivWithinAt.congr
    (fun _ hy => sat_left hy) (sat_left hx)

private theorem sat_has_right (hx : π/2 ≤ x) :
    HasDerivWithinAt sat (√(1 - sat x ^ 2)) (Ici (π/2)) x := by
  rw [sat_right hx]
  norm_num
  exact (hasDerivAt_const x (1:ℝ)).hasDerivWithinAt.congr
    (fun _ hy => sat_right hy) (sat_right hx)

private theorem sat_has_mid (hx : x ∈ Icc (-(π/2)) (π/2)) :
    HasDerivWithinAt sat (√(1 - sat x ^ 2)) (Icc (-(π/2)) (π/2)) x := by
  rw [sat_mid hx, show 1 - sin x ^ 2 = cos x ^ 2 by linarith [sin_sq_add_cos_sq x],
    Real.sqrt_sq (cos_nonneg_of_mem_Icc hx)]
  exact (Real.hasDerivAt_sin x).hasDerivWithinAt.congr
    (fun _ hy => sat_mid hy) (sat_mid hx)

theorem sat_has (x : ℝ) : HasDerivAt sat (√(1 - sat x ^ 2)) x := by
  have ha := angle_gap
  rcases lt_trichotomy x (-(π/2)) with h | rfl | h
  · exact (sat_has_left h.le).hasDerivAt (Iic_mem_nhds h)
  · apply ((sat_has_left le_rfl).union (sat_has_mid ⟨le_rfl, ha.le⟩)).hasDerivAt
    rw [Iic_union_Icc (min_le_left _ _), max_eq_right ha.le]
    exact Iic_mem_nhds ha
  rcases lt_trichotomy x (π/2) with h' | rfl | h'
  · exact (sat_has_mid ⟨h.le, h'.le⟩).hasDerivAt (Icc_mem_nhds h h')
  · apply ((sat_has_mid ⟨ha.le, le_rfl⟩).union (sat_has_right le_rfl)).hasDerivAt
    rw [Icc_union_Ici (le_max_right _ _), min_eq_left ha.le]
    exact Ici_mem_nhds ha
  · exact (sat_has_right h'.le).hasDerivAt (Ici_mem_nhds h')

theorem sat_cont : Continuous sat :=
  continuous_iff_continuousAt.mpr fun x => (sat_has x).continuousAt

end MathLab.Window

