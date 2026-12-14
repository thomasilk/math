import MathLab.PoleTail
import MathLab.PoleDual

/-! The padded coordinates supply a chain of exactly the required length, including length zero. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

theorem front_shift (d : ℕ) {k j : ℕ} (hj : j < k) :
    forward d k (point j) = point (j+1) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [forward_apply,point_apply,point_apply,prefix_apply,stepWeight,lengthWeight,lengthWeight,
    Nat.sub_eq_zero_of_le hj.le,Nat.sub_eq_zero_of_le hj,heights_zero,div_one,ofReal_one,one_mul]

theorem front_power (d : ℕ) {k j : ℕ} (hj : j < k) :
    (add (forward d k) (measureAt (pad d k)) (point k)^j) (point 0) = point j := by
  induction j with
  | zero => rw [pow_zero,one_apply_eq_self]
  | succ i ih =>
    rw [pow_succ',mul_apply_eq_comp,ih (by omega),feedback,front_shift d (by omega),
      measureAt_apply,point_apply,pad_apply,ite_eq_left (by omega : i < k),
      ite_eq_right hj.ne,zero_smul,add_zero]

theorem front_room (d k : ℕ) :
    room (add (forward d k) (measureAt (pad d k)) (point k)) k := by
  cases k with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ k =>
    rw [room_succ]
    refine ⟨point 0,?_,by rw [front_power d (Nat.lt_succ_self k)]; exact point_ne k⟩
    rw [pow_succ',mul_apply_eq_comp,front_power d (Nat.lt_succ_self k),feedback,
      front_shift d (Nat.lt_succ_self k),measureAt_apply,point_apply,pad_apply,
      ite_eq_left (Nat.lt_succ_self k),ite_eq_left rfl,neg_one_smul,add_neg_cancel]

end MathLab.Pole
