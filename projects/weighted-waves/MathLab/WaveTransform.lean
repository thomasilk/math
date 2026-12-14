module

public import MathLab.WaveParts

/-! The same two-term calculation works for every nonzero frequency.
Consequently the weighted slice integral vanishes exactly at the desired roots. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

def residual (n : ℕ) (x : ℂ) := exp x * P n (-x) - P n x

variable {x : ℂ}

theorem residual_step (n : ℕ) (x : ℂ) :
    residual (n+2) x = (4*(n:ℂ)+6)*residual (n+1) x + x^2*residual n x := by
  simp only [residual,P_step]
  ring

theorem normalized (hx : x ≠ 0) (n : ℕ) :
    ∃ K : ℂ, K ≠ 0 ∧ evenPart n x = K * residual n x ∧
      x*oddPart n x = -K * residual (n+1) x := by
  induction n with
  | zero =>
    refine ⟨2/x,div_ne_zero (by norm_num) hx,?_,?_⟩
    · simp only [residual,P,mul_one]
      field_simp
      linear_combination even_zero x
    · simp only [residual,P]
      field_simp
      linear_combination x*odd_zero x - 2*even_zero x
  | succ n ih =>
    obtain ⟨K,hK,hi,hj⟩ := ih
    let T := -4*(n+1 : ℂ)*K/x^2
    have ha : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have ht : x^2*T = -4*(n+1 : ℂ)*K := by unfold T; field_simp
    have hn : evenPart (n+1) x = T*residual (n+1) x := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hx)
      linear_combination x*even_next x n + 4*(n+1:ℂ)*hj - residual (n+1) x*ht
    refine ⟨T,div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hK)
      (pow_ne_zero 2 hx),hn,?_⟩
    rw [odd_next,hi,hn,residual_step]
    linear_combination residual n x * ht

theorem slice_test (hx : x ≠ 0) (n : ℕ) :
    evenPart n x = 0 ↔ exp x * P n (-x) = P n x := by
  obtain ⟨K,hK,h,_⟩ := normalized hx n
  rw [h, mul_eq_zero_iff_left hK, residual, sub_eq_zero]

theorem slice_root (hx : x ≠ 0) {n : ℕ} (h : evenPart n x = 0) : Resonates n x :=
  ⟨hx, 1, isAlgebraic_one, one_ne_zero, by rw [one_mul]; exact (slice_test hx n).mp h⟩

end MathLab.Waves

