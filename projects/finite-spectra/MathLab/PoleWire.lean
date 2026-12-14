import MathLab.PolePair

/-! For a fixed operator and sensor, each connecting vector b gives a center. A link to the zeroth position makes the original operator injective. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay

def base := wire (unit 0)
def cable (b : Seq) : Pair := pair 0 (b - unit 0)

theorem base_wire (b : Seq) : add base sensor (cable b) = wire b := by
  ext v
  apply pair_ext
  · simp [cable,base]
  rw [feedback,WithLp.add_snd,WithLp.smul_snd,base,wire_R,cable,pairR,wire_R,smul_sub]
  abel

theorem base_inj : Function.Injective base := by
  suffices ∀ v : Pair, base v = 0 → v = 0 from fun u v he =>
    sub_eq_zero.mp (this (u-v) (by rw [map_sub,he,sub_self]))
  intro v hv
  have hr : right v.snd + sensor v • unit 0 = 0 := by
    rw [← wire_R,show wire (unit 0) = base from rfl,hv,WithLp.zero_snd]
  have hs : sensor v = 0 := by
    have hh := congrArg (fun w : Seq => w 0) hr
    have h0 := right_zero v.snd (show 0 < 1 by omega)
    rw [pow_one] at h0
    change right v.snd 0 + sensor v * unit 0 0 = (0:ℂ) at hh
    rwa [h0,zero_add,unit_self,mul_one] at hh
  apply pair_ext
  · rw [WithLp.zero_fst]
    have hu : left v.fst = 0 := by
      rw [← wire_L (unit 0),show wire (unit 0) = base from rfl,hv,WithLp.zero_fst]
    apply lp.ext
    funext i
    cases i with
    | zero => exact hs
    | succ i =>
      have hh := congrArg (fun w : Seq => w i) hu
      exact (mul_eq_zero.mp (show weight 1 1 i * v.fst (i+1) = 0 from hh)).resolve_left
        (ratio_nonzero i 1)
  rw [WithLp.zero_snd]
  rw [hs,zero_smul,add_zero] at hr
  exact right_inj (hr.trans (map_zero _).symm)

theorem wire_pow (b : Seq) (v : Pair) (n : ℕ) :
    ((wire b^n) v).fst = (left^n) v.fst := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ' left,mul_apply_eq_comp,mul_apply_eq_comp,wire_L,ih]

theorem wire_read (b : Seq) (v : Pair) (n : ℕ) :
    sensor ((wire b^n) v) = (n.factorial:ℂ)⁻¹ * v.fst n := by
  rw [sensor_eq,wire_pow,left_power,heights_zero,zero_add,heights]
  simp

theorem wire_room (b : Seq) (n : ℕ) :
    available (wire b) sensor n ↔ room (wire b) n := by
  rw [← base_wire]
  exact observed base_inj sensor (cable b) n

theorem wire_seen {b : Seq} {u : Pair} (hu : wire b u = 0) (hn : u ≠ 0) :
    sensor u ≠ 0 := by
  rw [← base_wire] at hu
  exact seen base_inj hu hn

theorem wire_silent (b : Seq) (v : Pair) (n : ℕ)
    (hz : ∀ j < n, sensor ((wire b^j) v) = 0) :
    ((wire b^n) v).snd = (right^n) v.snd := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ' right,mul_apply_eq_comp,mul_apply_eq_comp,wire_R,
      hz n (Nat.lt_succ_self _),zero_smul,add_zero,ih (fun j hj => hz _ (by omega))]

end MathLab.Pole
