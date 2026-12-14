module

public import MathLab.CodeDensity

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {x : ℕ → ℝ} {a : ℕ → ℕ} {t : ℝ}

theorem first (k : ℕ) {y : ℝ} (hy : seed ≤ y) : seed ≤ letter k y := by
  rw [letter,max_eq_left (seed_spec.1.le.trans hy)]
  have he : Real.exp seed ≤ y + (k+2 : ℝ) := by
    linarith [seed_spec.2,Nat.cast_nonneg (α := ℝ) k]
  exact (Real.log_exp seed).symm.le.trans (Real.log_le_log (Real.exp_pos _) he)

theorem Fits.approx (h : Fits a x) (n k : ℕ) :
    seed - x n ≤ (1/2)^k * seed := by
  have hp := seed_spec.1
  induction k generalizing n with
  | zero =>
    rw [pow_zero]
    linarith [h.pos n]
  | succ k ih =>
    rw [h.read n,pow_succ',mul_assoc]
    by_cases hn : seed ≤ x (n+1)
    · exact (sub_nonpos.mpr (first _ hn)).trans (by positivity)
    have hh := letter_le (a n) seed (x (n+1))
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hn))] at hh
    linarith [first (a n) le_rfl,ih (n+1)]

theorem Fits.min (h : Fits a x) (n : ℕ) : seed ≤ x n := by
  by_contra! h'
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr h') seed_spec.1)
    (show (1/2:ℝ) < 1 by norm_num)
  exact ((lt_div_iff₀ seed_spec.1).mp hk).not_ge (h.approx n k)

theorem Names.min (h : Names a t) : seed ≤ t := by
  obtain ⟨x,hx,rfl⟩ := h
  exact hx.min 0

theorem at_minimum (h : Names a seed) : a = blanks.val := by
  obtain ⟨x,hx,h0⟩ := h
  have lower (n : ℕ) (hn : x n = seed) : x (n+1) = seed ∧ a n = 0 := by
    have he := hx.exp n
    rw [hn,seed_spec.2] at he
    have ha := Nat.cast_nonneg (α := ℝ) (a n)
    have hl := hx.min (n+1)
    have hh : (a n : ℝ) = 0 := by linarith
    exact ⟨by linarith, by exact_mod_cast hh⟩
  have hh (n : ℕ) : x n = seed := by
    induction n with
    | zero => exact h0
    | succ n ih => exact (lower n ih).1
  exact funext fun n => (lower n (hh n)).2

theorem has_name (t : ℝ) : (∃ a : ℕ → ℕ, Names a t) ↔ seed ≤ t :=
  ⟨fun ⟨_,h⟩ => h.min,fun ht => ⟨_,greedy_names ht⟩⟩

end MathLab.LogCode

