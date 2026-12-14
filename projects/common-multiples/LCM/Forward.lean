import LCM.Means
import LCM.Finite

/-!
RH implies the strict integer inequality for every n ≥ 4.
-/
noncomputable section
namespace LCM
open Chebyshev Real MeasureTheory Questions


theorem square_bound (hRH : RiemannHypothesis) {n : ℝ} (hn : 64 ≤ n) :
    deficit (n^2) ≤ 121/500*n + 22/5 := by
  obtain ⟨c, hc, h⟩ := square_mean hRH hn
  have hn' : 0 < n := by linarith
  have hpos : 0 < n^2 := by positivity
  have hlog := log_div_sq hn
  have he := (weighted_size hpos hlog hc.1).trans
    (mul_le_mul_of_nonneg_left (lower_scale hn' hc.1) (by norm_num))
  have hu := weighted_size hpos hlog (hc.1.trans hc.2)
  rw [upper_scale hn'] at hu
  have hv := weighted_correction hpos hlog hc.1
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add he hu) hv) hpos.le).trans ?_)
  apply le_of_eq
  field_simp
  ring

theorem forward (hRH : RiemannHypothesis) (n : ℕ) (hn : 4 ≤ n) : Greater n := by
  rcases lt_or_ge n 64 with h|h
  · exact small n hn h
  · exact pass h (square_bound hRH (by exact_mod_cast h))

end LCM

