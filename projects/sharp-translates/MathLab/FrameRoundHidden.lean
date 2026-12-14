import MathLab.FrameModel

/-! Rounding the visible probability up leaves room to decrease the hidden
probability. A rational cap keeps the source dimension exact even when a = 1. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

theorem capped {s h : ℝ} {b : ℚ} (hs : s < h) (hh : 0 ≤ h)
    (hb : 0 ≤ (b:ℝ)) (hl : s ≤ b) :
    ∃ u : ℚ, 0 ≤ (u:ℝ) ∧ s ≤ u ∧ (u:ℝ) ≤ h ∧ (u:ℝ) ≤ b := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hs
  refine ⟨min b (max 0 r),?_⟩
  rw [Rat.cast_min,Rat.cast_max,Rat.cast_zero]
  exact ⟨le_min hb (le_max_left ..),le_min hl (le_max_of_le_right hr.le),
    (min_le_right ..).trans (max_le hh hr'.le), min_le_left ..⟩

theorem shrink {a c p u : ℝ} {s q P : ℚ} (hP : (P:ℝ) = p)
    (hs : (s:ℝ) < 1) (ha : a*p ≤ p) (hu : 0 ≤ u)
    (hd : (1-(s:ℝ))*u = (a-c)*p)
    (hlo : c*p < (s:ℝ)*q) (hhi : (s:ℝ)*q < p) :
    ∃ v : ℚ, 0 ≤ (v:ℝ) ∧ (v:ℝ) ≤ u ∧
      a*p ≤ (s:ℝ)*q+(1-(s:ℝ))*v ∧ (s:ℝ)*q+(1-(s:ℝ))*v ≤ p := by
  let b := (P-s*q)/(1-s)
  have he : (b:ℝ) = (p-(s:ℝ)*q)/(1-(s:ℝ)) := by unfold b; push_cast; rw [hP]
  have hp := sub_pos.mpr hs
  have hb : 0 ≤ (b:ℝ) := by rw [he]; exact div_nonneg (sub_nonneg.mpr hhi.le) hp.le
  let l := (a*p-(s:ℝ)*q)/(1-(s:ℝ))
  have hl : l < u := (div_lt_iff₀ hp).mpr (by linarith only [hd,hlo])
  have hl' : l ≤ (b:ℝ) := by
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [ha]) hp.le
  obtain ⟨v,hv,hv',hle,hb'⟩ := capped hl hu hb hl'
  rw [he] at hb'
  refine ⟨v,hv,hle,?_⟩
  constructor
  · linarith only [(div_le_iff₀ hp).mp hv']
  · linarith only [(le_div_iff₀ hp).mp hb']

end Stars.Two

end MathLab.Fill
