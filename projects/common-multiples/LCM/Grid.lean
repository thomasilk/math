import LCM.Margin
import LCM.Transfer

/-!
For a deficit look back to the last square. For an excess look ahead
to the next square. Each move costs at most three square roots.
-/
noncomputable section
namespace LCM
open Real Chebyshev

theorem rough {x e : ℝ} (hx : 0 ≤ x) (he : e = 1 ∨ e = -1) :
    e * deficit x ≤ 7 * x := by
  have ha : average x ≤ psi x := by
    refine (intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 2)
      (integrable_profile hx) (intervalIntegrable_const (c := psi x)) ?_).trans ?_
    · intro u hu
      exact psi_mono (div_le_self hx hu.1)
    · norm_num
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold deficit
  rcases he with rfl|rfl
  · nlinarith [average_nonneg x]
  · nlinarith [psi_seven hx]

theorem step {x e : ℝ} (hx : 1 ≤ x) (he : e = 1 ∨ e = -1) :
    ∃ n : ℕ, 0 < n ∧ √x < (n:ℝ)+1 ∧ (n:ℝ) ≤ 2*√x ∧
      e * deficit x ≤ e * deficit ((n:ℝ)^2) + 3*√x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hr : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt hx
  have hs := Real.sq_sqrt hx0
  let k := ⌊√x⌋₊
  have hl : (k:ℝ) ≤ √x := Nat.floor_le (sqrt_nonneg _)
  have hu : √x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 0 < k := Nat.floor_pos.mpr hr
  have hk0 : 0 ≤ (k:ℝ) := by positivity
  have hlog : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rcases he with rfl|rfl
  · refine ⟨k, hk, hu, by linarith, ?_⟩
    have hlo : (k:ℝ)^2 ≤ x := by nlinarith only [hl, hs, hk0]
    have hhi : x-(k:ℝ)^2 ≤ 3*√x := by nlinarith only [hl, hu, hs, hr]
    unfold deficit
    linarith only [average_mono (sq_nonneg _) hlo, hhi,
      mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hlo)]
  · refine ⟨k+1, by omega, ?_, ?_, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · have hhi : x ≤ ((k:ℝ)+1)^2 := by nlinarith only [hs, hu, hr]
      have hlo : ((k:ℝ)+1)^2-x ≤ 3*√x := by nlinarith only [hl, hs, hr, hk0]
      unfold deficit
      linarith only [average_mono hx0 hhi, hlo,
        mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hhi)]

theorem square_signed {n : ℕ} (hn : 0 < n) {e B : ℝ} (he : e = 1 ∨ e = -1)
    (hb : -e * excess n ≤ B * n) :
    e * deficit ((n:ℝ)^2) ≤ B + 7*n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hp
  unfold deficit
  unfold excess at hb
  rcases he with rfl|rfl
  · nlinarith only [hb, (boxes hn).2, psi_seven (sq_nonneg (n:ℝ))]
  · nlinarith only [hb, (boxes hn).1, psi_nonneg ((n:ℝ)^2/2), sq_nonneg (n:ℝ)]

end LCM

