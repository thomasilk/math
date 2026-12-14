import MathLab.FrameGuaranteed

/-! A complete scalar test for any budget. Each integer t indexes an
interval on which exactly t copies are affordable. -/
noncomputable section
namespace MathLab.Fill
open Real

def cell (r c L : ℝ) (t : ℕ) : ℝ :=
  r*(1-(1-(L*c/r)/(t+1))^t)

def payable (a c r L w : ℝ) : Prop :=
  if L*a < 1 then w ≤ 0 else
    ∀ t : ℕ, L*c/r < (t:ℝ)+1 → w ≤ cell r c L t

variable {a c r D n p L w : ℝ} {t : ℕ}

theorem guaranteed_normal (hD : 0 < D) (hn : n = p*D) :
    guaranteed r c D n t = guaranteed r c 1 p t * D := by
  subst n
  unfold guaranteed
  dsimp only
  rw [mul_one,← mul_assoc c, ← max_mul_of_nonneg _ _ hD.le,
    mul_div_mul_right _ _ hD.ne',mul_right_comm _ D]

theorem payable_le (hr : 0 < r) (ha : 1 ≤ L*a) (h : payable a c r L w) :
    w ≤ r := by
  rw [payable,ite_eq_right (not_lt.mpr ha)] at h
  obtain ⟨t,ht⟩ := exists_nat_gt (L*c/r)
  have ht' : L*c/r < (t:ℝ)+1 := by linarith
  refine (h t ht').trans ?_
  have hi := (div_lt_one (show (0:ℝ) < t+1 by positivity)).mpr ht'
  exact mul_le_of_le_one_right hr.le (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hi.le) _))

theorem enough_at_price (ha : 0 < a) (hc : 0 < c) (hr : 0 < r)
    (hp : 0 < p) (hpa : a*p ≤ 1) (hL : 0 ≤ L) (h : payable a c r L w) :
    ∃ t : ℕ, t*p ≤ L ∧ w ≤ guaranteed r c 1 p t := by
  rcases lt_or_ge (L*a) 1 with h₁|h₁
  · rw [payable,ite_eq_left h₁] at h
    exact ⟨0,by simpa using hL,by simpa [guaranteed] using h⟩
  let t := ⌊L/p⌋₊
  have hpL : p ≤ L :=
    le_of_mul_le_mul_left (hpa.trans (by rwa [mul_comm L] at h₁)) ha
  have ht : 1 ≤ t := Nat.le_floor (by rwa [Nat.cast_one,one_le_div hp])
  have ht' : (t:ℝ)*p ≤ L := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hL hp.le))
  refine ⟨t,ht',?_⟩
  unfold guaranteed
  dsimp only
  rw [mul_one]
  rcases le_or_gt r (c*p) with hh|hh
  · rw [max_eq_right hh,div_self (mul_pos hc hp).ne',sub_self,zero_pow (Nat.ne_of_gt ht),
      sub_zero,mul_one]
    exact (payable_le hr h₁ h).trans hh
  rw [max_eq_left hh.le]
  have hi := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (L/p))
  have hz : L*c/r < (t+1)*(c*p/r) := by
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hr]
    change L < ((t:ℝ)+1)*p at hi
    linarith only [mul_lt_mul_of_pos_right hi hc]
  have hq := (div_lt_one hr).mpr hh
  have hsmall := hz.trans_le (mul_le_of_le_one_right (by positivity) hq.le)
  rw [payable,ite_eq_right (not_lt.mpr h₁)] at h
  apply (h t hsmall).trans
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (sub_nonneg.mpr hq.le)
  apply sub_le_sub_left
  rw [div_le_iff₀ (by positivity : 0 < (t:ℝ)+1),mul_comm (c*p/r)]
  exact hz.le

end MathLab.Fill
