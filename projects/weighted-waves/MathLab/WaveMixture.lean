module

public import MathLab.WaveLimits

/-! The one-power restriction matters. At a sufficiently high frequency
a positive linear combination of powers 0, 1 and 3 always vanishes. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

def A (n : ℕ) := (n+2 : ℝ)*(4*n+6)
def B (n : ℕ) := 4*(n+2 : ℝ)*(n+1)
def band (r : ℝ) (n : ℕ) := evenPart n (2*I*r)

theorem A_pos (n : ℕ) : 0 < A n := by unfold A; positivity
theorem B_pos (n : ℕ) : 0 < B n := by unfold B; positivity

theorem three_terms (r : ℝ) (n : ℕ) :
    (r:ℂ)^2 * band r (n+2) = A n * band r (n+1) - B n * band r n := by
  let x := 2*I*r
  have he := even_next x (n+1)
  have ho := odd_next x n
  rw [Nat.cast_succ] at he
  have hx : x^2 = -4*(r:ℂ)^2 := by
    unfold x
    rw [mul_pow,mul_pow,I_sq]
    ring
  unfold A B band
  push_cast
  change _ * evenPart _ x = _ * evenPart _ x - _ * evenPart _ x
  linear_combination -(x/4)*he - (n+2:ℂ)*ho + (evenPart (n+2) x / 4)*hx

def middle (n : ℕ) (r : ℝ) := B (n+1)*r^2 - A (n+1)*A n
def threshold (n : ℕ) := Real.sqrt (A (n+1)*A n/B (n+1))

theorem middle_pos {r : ℝ} {n : ℕ} (hr : threshold n < r) : 0 < middle n r := by
  have hp := B_pos (n+1)
  have hu := div_pos (mul_pos (A_pos (n+1)) (A_pos n)) hp
  have ht : 0 ≤ threshold n := Real.sqrt_nonneg _
  have hs := (sq_lt_sq₀ ht (ht.trans hr.le)).mpr hr
  rw [threshold,Real.sq_sqrt hu.le,div_lt_iff₀ hp] at hs
  unfold middle
  linarith

theorem cancel_three (r : ℝ) (n : ℕ) :
    ↑(A (n+1)*B n) * band r n + ↑(middle n r) * band r (n+1) +
      (r:ℂ)^4 * band r (n+3) = 0 := by
  unfold middle
  push_cast
  linear_combination (A (n+1):ℂ)*three_terms r n + (r:ℂ)^2*three_terms r (n+1)

end MathLab.Waves

