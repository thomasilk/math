import MathLab.FrameCellSlope

/-! Locate the first minimum by comparing neighboring terms. -/
noncomputable section
namespace MathLab.Fill
open Real

variable {a c r L w : ℝ} {i j t u : ℕ}

theorem cell_log_iff (hr : 0 < r) (hh : L*c/r < 2) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    cell r c L i ≤ cell r c L j ↔
      logMiss (L*c/r) (j+1) ≤ logMiss (L*c/r) (i+1) := by
  have hp (s : ℕ) (hs : 1 ≤ s) : 0 < 1-L*c/r/(s+1) := by
    refine sub_pos.mpr ((div_lt_one (by positivity)).mpr (hh.trans_le ?_))
    exact_mod_cast (by omega : 2 ≤ s+1)
  simp only [cell, mul_le_mul_iff_right₀ hr, sub_le_sub_iff_left,logMiss,add_sub_cancel_right]
  rw [← log_le_log_iff (pow_pos (hp j hj) _) (pow_pos (hp i hi) _),log_pow,log_pow]

theorem cell_slides (hr : 0 < r) (hh : 0 < L*c/r) (hh' : L*c/r < 2)
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t) (htu : t < u)
    (h : cell r c L i ≤ cell r c L j) : cell r c L t ≤ cell r c L u := by
  have ht : 1 ≤ t := by omega
  apply (cell_log_iff hr hh' ht (by omega : 1 ≤ u)).mpr
  apply logMiss_slides hh hh' (x := (i:ℝ)+1) (y := (j:ℝ)+1)
  · exact hh'.trans_le (by exact_mod_cast (by omega : 2 ≤ i+1))
  · exact_mod_cast Nat.add_lt_add_right hij 1
  · exact_mod_cast Nat.add_le_add_right hjt 1
  · exact_mod_cast Nat.add_lt_add_right htu 1
  · exact (cell_log_iff hr hh' hi (by omega : 1 ≤ j)).mp h

/-- At the earliest minimum, the left comparison is strict unless
we are at the first positive index. The right comparison allows a tie. -/
def firstMinimum (r c L : ℝ) (t : ℕ) : Prop :=
  1 ≤ t ∧ (1 < t → cell r c L t < cell r c L (t-1)) ∧ cell r c L t ≤ cell r c L (t+1)

theorem minimum_exists (hr : 0 < r) (hh : 0 < L*c/r) (hh' : L*c/r < 2) :
    ∃ t : ℕ, t ≤ lastIndex (L*c/r) ∧ firstMinimum r c L t := by
  classical
  let P := fun t => 1 ≤ t ∧ cell r c L t ≤ cell r c L (t+1)
  have he : P (lastIndex (L*c/r)) :=
    ⟨le_max_left ..,cell_tail hr hh hh' (le_max_left ..) (final_index hh') (Nat.le_succ _)⟩
  have hex : ∃ t, P t := ⟨_,he⟩
  obtain ⟨h₁,h₂⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,Nat.find_min' hex he,h₁,?_,h₂⟩
  intro ht
  apply lt_of_not_ge
  intro h
  apply Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  exact ⟨by omega,by rwa [Nat.sub_add_cancel h₁]⟩

theorem minimum_left (hr : 0 < r) (hh : 0 < L*c/r) (hh' : L*c/r < 2)
    (h : firstMinimum r c L t) (hi : 1 ≤ i) (hit : i < t) :
    cell r c L t < cell r c L i := by
  have h₁ := h.2.1 (by omega)
  rcases (by omega : i = t-1 ∨ i < t-1) with rfl|hl
  · exact h₁
  refine h₁.trans (lt_of_not_ge ?_)
  intro he
  exact (not_le.mpr h₁) (cell_slides hr hh hh' hi hl le_rfl (by omega : t-1 < t) he)

theorem minimum_global (hr : 0 < r) (hh : 0 < L*c/r) (hh' : L*c/r < 2)
    (h : firstMinimum r c L t) (hi : 1 ≤ i) :
    cell r c L t ≤ cell r c L i := by
  rcases lt_trichotomy i t with hl|rfl|hu
  · exact (minimum_left hr hh hh' h hi hl).le
  · exact le_rfl
  rcases Nat.eq_or_lt_of_le hu with he|he
  · rw [← he]
    exact h.2.2
  exact h.2.2.trans (cell_slides hr hh hh' h.1 (Nat.lt_succ_self t) le_rfl he h.2.2)

theorem compare_minimum (hr : 0 < r) (hh : 0 < L*c/r) (hh' : L*c/r < 2)
    (h : firstMinimum r c L t) (hi : 1 ≤ i) :
    cell r c L i ≤ cell r c L (i+1) ↔ t ≤ i := by
  constructor
  · intro he
    by_contra! hlt
    apply (not_le.mpr (minimum_left hr hh hh' h hi hlt))
    rcases Nat.eq_or_lt_of_le hlt with ht|ht
    · rw [← ht]
      exact he
    exact he.trans (cell_slides hr hh hh' hi (Nat.lt_succ_self i) le_rfl ht he)
  · intro he
    rcases he.eq_or_lt with rfl|hlt
    · exact h.2.2
    exact cell_slides hr hh hh' h.1 (Nat.lt_succ_self t) hlt (Nat.lt_succ_self i) h.2.2

theorem minimum_price (hr : 0 < r) (ha : 1 ≤ L*a) (hs : 1 ≤ L*c/r) (hh : L*c/r < 2)
    (h : firstMinimum r c L t) :
    payable a c r L w ↔ w ≤ cell r c L t := by
  rw [payable,ite_eq_right (not_lt.mpr ha)]
  constructor
  · intro hw
    have ht := h.1
    exact hw t (hh.trans_le (by exact_mod_cast (by omega : 2 ≤ t+1)))
  · intro hw i hi
    have h₁ : 1 ≤ i := by
      by_contra! hu
      rw [show i = 0 by omega, Nat.cast_zero,zero_add] at hi
      exact (not_lt.mpr hs) hi
    exact hw.trans (minimum_global hr (zero_lt_one.trans_le hs) hh h h₁)

theorem minimum_one (hr : 0 < r) (hh : 0 < L*c/r) :
    firstMinimum r c L 1 ↔ L*c/r ≤ 3/2 := by
  have he : firstMinimum r c L 1 ↔ cell r c L 1 ≤ cell r c L 2 :=
    ⟨fun h => h.2.2,fun h => ⟨le_rfl,fun hi => by omega,h⟩⟩
  rw [he]
  unfold cell
  rw [mul_le_mul_iff_right₀ hr]
  norm_num
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hh
    nlinarith only [h]
  · intro h
    nlinarith only [mul_le_mul_of_nonneg_right h hh.le]

end MathLab.Fill
