import MathLab.FrameCellTail
import MathLab.FrameBudgetCells

/-! Only a finite initial segment needs to be tested below the cutoff. -/
noncomputable section
namespace MathLab.Fill
open Real

open Set

variable {a c r L w h : ℝ} {N t : ℕ}

theorem cell_tail (hr : 0 < r) (hh : 0 < L*c/r) (hh' : L*c/r < 2)
    (hN : 1 ≤ N) (hc : L*c/r ≤ (2-L*c/r)*((N:ℝ)+1)) (ht : N ≤ t) :
    cell r c L N ≤ cell r c L t := by
  have hb : (2:ℝ) ≤ N+1 := by exact_mod_cast (by omega : 2 ≤ N+1)
  have ht' : (N:ℝ)+1 ≤ t+1 := by exact_mod_cast Nat.add_le_add_right ht 1
  have hn := hh'.trans_le hb
  have h₁ := logMiss_late hh hh' hb hc (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht') ht'
  simp only [logMiss,add_sub_cancel_right] at h₁
  unfold cell
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply sub_le_sub_left
  rw [← log_le_log_iff (pow_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (hn.trans_le ht'))) _) (pow_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr hn)) _),
      log_pow,log_pow]
  exact h₁

/-- Last index required. For h in [1,2) one may take
max(1, ceil(h/(2-h)-1)). -/
def lastIndex (h : ℝ) : ℕ := max 1 ⌈h/(2-h)-1⌉₊

theorem finite_test (hr : 0 < r) (ha : 1 ≤ L*a) (hs : 1 ≤ L*c/r) (hh : L*c/r < 2)
    (hN : 1 ≤ N) (hc : L*c/r ≤ (2-L*c/r)*((N:ℝ)+1)) :
    payable a c r L w ↔ ∀ t : ℕ, 1 ≤ t → t ≤ N → w ≤ cell r c L t := by
  rw [payable,ite_eq_right (not_lt.mpr ha)]
  constructor
  · intro h t ht _
    exact h t (hh.trans_le (by exact_mod_cast (by omega : 2 ≤ t+1)))
  · intro h t ht
    have ht' : 1 ≤ t := by
      by_contra! h
      rw [show t = 0 by omega, Nat.cast_zero,zero_add] at ht
      exact (not_lt.mpr hs) ht
    rcases le_total t N with h₁|h₁
    · exact h t ht' h₁
    exact (h N hN le_rfl).trans (cell_tail hr (zero_lt_one.trans_le hs) hh hN hc h₁)

theorem final_index (hh : h < 2) : h ≤ (2-h)*((lastIndex h:ℝ)+1) := by
  rw [mul_comm,← div_le_iff₀ (sub_pos.mpr hh),← sub_le_iff_le_add]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

theorem finite_exact (hr : 0 < r) (ha : 1 ≤ L*a) (hs : 1 ≤ L*c/r) (hh : L*c/r < 2) :
    payable a c r L w ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ lastIndex (L*c/r) → w ≤ cell r c L t :=
  finite_test hr ha hs hh (le_max_left ..) (final_index hh)

theorem two_comparisons (hr : 0 < r) (ha : 1 ≤ L*a) (hs : 1 ≤ L*c/r)
    (hh : L*c/r ≤ 3/2) :
    payable a c r L w ↔ w ≤ L*c/2 := by
  have h₁ : L*c/r < 2 := by linarith
  have h₂ : L*c/r ≤ (2-L*c/r)*(((2:ℕ):ℝ)+1) := by norm_num; linarith
  rw [finite_test hr ha hs h₁ (by decide : 1 ≤ 2) h₂]
  have he : cell r c L 1 = L*c/2 := by norm_num [cell];field_simp
  have hl : cell r c L 1 ≤ cell r c L 2 := by
    unfold cell
    apply mul_le_mul_of_nonneg_left _ hr.le
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_right hh (zero_le_one.trans hs)]
  constructor
  · intro h
    exact (h 1 le_rfl (by decide)).trans he.le
  · intro h t ht ht'
    apply (h.trans he.ge).trans
    rcases (by omega : t = 1 ∨ t = 2) with rfl|rfl
    · exact le_rfl
    exact hl

end MathLab.Fill
