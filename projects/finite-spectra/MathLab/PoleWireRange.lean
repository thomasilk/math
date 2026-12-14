import MathLab.PoleWire

/-! The exact number of available positions is the largest k for which the connecting vector has a k-step preimage under the forward shift. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {b : Seq} {n : ℕ}

theorem right_part (hb : ∃ w : Seq, (right^n) w = b) (v : Pair) :
    ∃ w : Seq, (right^n) w = ((wire b^n) v).snd := by
  induction n with
  | zero => exact ⟨v.snd,by rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := hb
    have hh : ∃ u : Seq, (right^n) u = b := by
      exact ⟨right w,by rw [← mul_apply_eq_comp,← pow_succ,hw]⟩
    obtain ⟨u,hu⟩ := ih hh
    refine ⟨u+sensor ((wire b^n) v) • w,?_⟩
    rw [map_add,map_smul,hw,pow_succ',pow_succ' (wire b),mul_apply_eq_comp,
      mul_apply_eq_comp,hu,wire_R]

theorem need_range (hr : room (wire b) n) : ∃ w : Seq, (right^n) w = b := by
  induction n with
  | zero => exact ⟨b,by rw [pow_zero,one_apply_eq_self]⟩
  | succ n ih =>
    obtain ⟨v,hv,hn⟩ := room_succ.mp hr
    rw [pow_succ',mul_apply_eq_comp] at hv
    let c := sensor ((wire b^n) v)
    have hc : c ≠ 0 := wire_seen hv hn
    obtain ⟨w,hw⟩ := right_part (ih (room_short hr (Nat.le_succ n))) v
    have hz : right (((wire b^n) v).snd) + c • b = 0 := by
      rw [show c = sensor ((wire b^n) v) from rfl,← wire_R,hv,WithLp.zero_snd]
    refine ⟨-(c⁻¹ • w),?_⟩
    rw [map_neg,map_smul,pow_succ',mul_apply_eq_comp,hw,
      eq_neg_of_add_eq_zero_left hz,smul_neg,neg_neg,inv_smul_smul₀ hc]

theorem give_range (hb : ∃ w : Seq, (right^n) w = b) : room (wire b) n := by
  cases n with
  | zero => intro j hj;omega
  | succ n =>
    obtain ⟨w,hw⟩ := hb
    let c := (n.factorial:ℂ)⁻¹
    let v := pair (unit n) (-(c • w))
    have hr : sensor ((wire b^n) v) = c := by rw [wire_read];unfold v;rw [pairL,unit_self,mul_one]
    have hn : ((wire b)^n) v ≠ 0 := by
      intro he
      rw [he,map_zero] at hr
      have hh : c ≠ 0 := inv_ne_zero (by exact_mod_cast n.factorial_ne_zero)
      exact hh hr.symm
    refine room_succ.mpr ⟨v,pair_ext ?_ ?_,hn⟩
    · rw [wire_pow,WithLp.zero_fst,show v.fst = unit n from rfl]
      exact left_unit_zero (Nat.lt_succ_self _)
    have hz (j : ℕ) (hj : j < n) : sensor ((wire b^j) v) = 0 := by
      rw [wire_read,show v.fst = unit n from rfl,unit_ne hj.ne,mul_zero]
    rw [pow_succ',mul_apply_eq_comp,wire_R,hr,wire_silent b v n hz,← mul_apply_eq_comp,
      ← pow_succ',show v.snd = -(c • w) from rfl,map_neg,map_smul,hw,neg_add_cancel,WithLp.zero_snd]

theorem capacity_range (b : Seq) (n : ℕ) :
    room (wire b) n ↔ ∃ w : Seq, (right^n) w = b := ⟨need_range,give_range⟩

theorem finite_room (m n : ℕ) : room (wire (unit m)) n ↔ n ≤ m :=
  (capacity_range _ _).trans (unit_range m n)

theorem infinite_room (n : ℕ) : room (wire 0) n :=
  give_range ⟨0,map_zero _⟩

end MathLab.Pole
