module

public import MathLab.WaveDistances
public import MathLab.WaveBall

/-! The integral for each pair may have its own exponent. Taking all of them
equal gives pairwise orthogonality for a single measure. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open MeasureTheory Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

theorem twoI_ne : (2:ℂ)*I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero

theorem ball_root (hd : Module.finrank ℝ E = 2*m+1) {k : ℕ} {w : E}
    (h : ballValue k w = 0) : 0 < ‖w‖ ∧ Resonates (m+k) (2*I*‖w‖) := by
  have hw : w ≠ 0 := by
    rintro rfl
    exact origin k h
  have hn := norm_pos_iff.mpr hw
  exact ⟨hn,slice_root (mul_ne_zero twoI_ne (ofReal_ne_zero.mpr hn.ne'))
    ((ball_test hd k w).mp h)⟩

theorem ball_index (δ : Discrepancy) (hd : Module.finrank ℝ E = 2*m+1) (hm : 0 < m)
    {k l : ℕ} {w v : E} (h : ballValue k w = 0) (g : ballValue l v = 0)
    (he : ‖w‖ = ‖v‖) : k = l := by
  have ha := (ball_root hd h).2
  rw [he] at ha
  exact Nat.add_left_cancel (index_unique δ ha (by omega) (ball_root hd g).2 (by omega))

theorem ball_bound (δ : Discrepancy) (hd : Module.finrank ℝ E = 2*m+1) (hm : 0 < m)
    {ι : Type} [Fintype ι] (w : ι → E)
    (he : ∀ i j, i ≠ j → ∃ k : ℕ, ballValue k (w i - w j) = 0) :
    Fintype.card ι ≤ 2*m+2 := by
  rw [show 2*m+2 = Module.finrank ℝ E + 1 by omega]
  apply point_bound δ twoI_ne w
  intro i j hij
  obtain ⟨k,hk⟩ := he i j hij
  obtain ⟨hp,hr⟩ := ball_root hd hk
  exact ⟨hp,m+k,by omega,hr⟩

def plane (w t : E) := exp (I*↑(inner ℝ w t))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem plane_product (u v t : E) : plane u t * star (plane v t) = plane (u-v) t := by
  unfold plane
  change _ * (starRingEnd ℂ) (exp _) = _
  rw [← exp_conj,map_mul,conj_I,conj_ofReal,← exp_add,
    inner_sub_left,ofReal_sub]
  congr 1
  ring

theorem plane_test (k : ℕ) (u v : E) :
    (∫ t in ball (0:E) 1, (↑((1-‖t‖^2)^k : ℝ) : ℂ) * (plane u t * star (plane v t))) =
      ballValue k (u-v) := by
  simp only [plane_product]
  rfl

end MathLab.Waves

