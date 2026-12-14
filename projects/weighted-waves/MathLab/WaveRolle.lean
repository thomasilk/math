module

public import MathLab.WaveOsc
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Between two positive zeros at one weight lies a zero for the next weight. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

theorem osc_relate (n : ℕ) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (osc n) d t ∧
      2*t*d - (4*n+2)*osc n t = -osc (n+1) t := by
  cases n with
  | zero =>
    refine ⟨Real.cos t,?_,?_⟩
    · simpa only [show osc 0 = Real.sin from by ext; simp [osc]] using Real.hasDerivAt_sin t
    · simp [osc]
  | succ n =>
    refine ⟨_,osc_deriv n t,?_⟩
    rw [osc_next,Nat.cast_succ]
    ring

def scaled (n : ℕ) (t : ℝ) := osc n t / t^(2*n+1)
def rateScaled (n : ℕ) (t : ℝ) := -(t^(2*n)*osc (n+1) t)/(2*(t^(2*n+1))^2)

theorem scaled_deriv (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scaled n) (rateScaled n t) t := by
  obtain ⟨d,h,h'⟩ := osc_relate n t
  have hh := h.fun_div ((hasDerivAt_id' t).fun_pow (2*n+1)) (pow_ne_zero _ ht.ne')
  simp only [Nat.add_sub_cancel,mul_one,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one] at hh
  unfold scaled rateScaled
  convert hh using 1
  rw [div_eq_div_iff (by positivity) (by positivity),pow_succ]
  linear_combination -(t^(2*n))*(t^(2*n)*t)^2 * h'

theorem next_zero (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (pa : osc n a = 0) (pb : osc n b = 0) :
    ∃ t ∈ Set.Ioo a b, osc (n+1) t = 0 := by
  have hc : ContinuousOn (scaled n) (Set.Icc a b) :=
    fun t ht => (scaled_deriv n (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have he : scaled n a = scaled n b := by simp [scaled,pa,pb]
  obtain ⟨t,ht,hy⟩ := exists_hasDerivAt_eq_zero hab hc he
    (f' := rateScaled n) (fun _ hx => scaled_deriv n (ha.trans hx.1))
  have hp := ha.trans ht.1
  refine ⟨t,ht,?_⟩
  by_contra hn
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne') hn))
    (by positivity) hy

theorem brackets (n : ℕ) :
    ∃ r : ℕ → ℝ, StrictMono r ∧ ∀ j : ℕ, (j+1:ℝ)*Real.pi ≤ r j ∧
      r j ≤ (j+n+1 : ℝ)*Real.pi ∧ osc n (r j) = 0 := by
  induction n with
  | zero =>
    refine ⟨fun j => (j+1:ℝ)*Real.pi,?_,?_⟩
    · exact fun _ _ h => mul_lt_mul_of_pos_right (by gcongr) Real.pi_pos
    · intro j
      simp only [Nat.cast_zero,add_zero,le_refl,true_and,osc]
      simpa only [Nat.cast_succ] using Real.sin_nat_mul_pi (j+1)
  | succ n ih =>
    obtain ⟨r,hr,h⟩ := ih
    have step (j : ℕ) : ∃ t ∈ Set.Ioo (r j) (r (j+1)), osc (n+1) t = 0 :=
      next_zero n (lt_of_lt_of_le (by positivity) (h j).1) (hr (Nat.lt_succ_self j))
        (h j).2.2 (h _).2.2
    choose t ht hz using step
    refine ⟨t,strictMono_nat_of_lt_succ fun j => (ht j).2.trans (ht (j+1)).1,?_⟩
    intro j
    refine ⟨(h j).1.trans (ht j).1.le, ((ht j).2.le.trans (h _).2.1).trans ?_, hz j⟩
    push_cast
    exact le_of_eq (by ring)

theorem find_root (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ s : ℝ, R < s ∧ s ≤ R + (n+2 : ℝ)*Real.pi ∧ evenPart n (2*I*s) = 0 := by
  obtain ⟨r,_,h⟩ := brackets n
  let j := ⌈R/Real.pi⌉₊
  obtain ⟨hl,hu,hz⟩ := h j
  have ha : R ≤ (j:ℝ)*Real.pi := (div_le_iff₀ Real.pi_pos).mp (Nat.le_ceil _)
  have hb : (j:ℝ)*Real.pi < R+Real.pi := by
    have hh := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg hR Real.pi_pos.le)) Real.pi_pos
    rw [add_mul,div_mul_cancel₀ _ Real.pi_pos.ne',one_mul] at hh
    exact hh
  have hs : R < r j := by linarith [Real.pi_pos]
  exact ⟨r j,hs,by linarith,(osc_slice n (hR.trans_lt hs)).mpr hz⟩

end MathLab.Waves

