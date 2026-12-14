module

public import MathLab.CodeGreedy

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {s t : ℝ}

theorem stretch (k : ℕ) (hs : seed ≤ s) (h : s ≤ t) :
    letter k s ≤ letter k t ∧
    (seed+2) * (letter k t - letter k s) ≤ t-s := by
  have hp := seed_spec.1
  have hb : 0 < s + (k+2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha : 0 < t + (k+2 : ℝ) := by linarith
  rw [letter,letter,max_eq_left (hp.le.trans hs),max_eq_left (hp.le.trans (hs.trans h))]
  have hl := Real.log_le_log hb (add_le_add_left h (k+2 : ℝ))
  refine ⟨hl,?_⟩
  have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at hh
  have h1 : seed+2 ≤ s + (k+2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hl)]

/-- Keep n digits of the greedy expansion, then use zero indefinitely. -/
def cut (t : ℝ) : ℕ → Word
  | 0 => blanks
  | n+1 => prepend (take t) (cut (rest t) n)

theorem cut_zero (t : ℝ) (n : ℕ) : EventuallyZero (cut t n) := by
  induction n generalizing t with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => exact add_prefix _ (ih _)

theorem below (ht : seed ≤ t) (n : ℕ) : X (cut t n) ≤ t := by
  induction n generalizing t with
  | zero => rwa [cut,blank_value]
  | succ n ih =>
    rw [cut,prefixed]
    exact (stretch _ (least _) (ih (step ht).1)).1.trans (parse ht).le

theorem error (ht : seed ≤ t) (n : ℕ) :
    (seed+2)^(n+1) * (t - X (cut t (n+1))) < 1 := by
  have hh := seed_spec.1
  induction n generalizing t with
  | zero =>
    rw [cut,cut,prefixed,blank_value,pow_one]
    have h := (stretch (take t) le_rfl (step ht).1).2
    rw [parse ht] at h
    linarith [(step ht).2]
  | succ n ih =>
    have h := (stretch (take t) (least _) (below (step ht).1 (n+1))).2
    rw [parse ht] at h
    rw [cut,prefixed,pow_succ _ (n+1),mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt (ih (step ht).1)

/-- The closure, phrased as one-sided approximation with an arbitrary tolerance. -/
theorem density (t : ℝ) : seed ≤ t ↔
    ∀ ε : ℝ, 0 < ε → ∃ b : Word, EventuallyZero b ∧ X b ≤ t ∧ t-X b < ε := by
  refine ⟨fun ht ε he => ?_,fun h => ?_⟩
  · have hb := seed_spec.1
    have hu : (seed+2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he hu
    refine ⟨cut t (n+1),cut_zero _ _,below ht _,?_⟩
    apply lt_of_lt_of_le _ ((pow_le_pow_of_le_one (by positivity) hu.le (Nat.le_succ n)).trans hn.le)
    rw [inv_pow,← one_div,lt_div_iff₀ (by positivity),mul_comm]
    exact error ht n
  · obtain ⟨b,_,h1,_⟩ := h 1 one_pos
    exact (least b).trans h1

end MathLab.LogCode

