import MathLab.FrameDensity

/-! Choose an integral number of copies and inactive coordinates
so that the mean square condition holds with exact equality. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset

def copies (N : ℕ) := (8*N-1)^2
def idle (N : ℕ) := (N^4).choose (N^3) * (24*N-1)
def total (N : ℕ) := (N^4).choose (N^3) * copies N + idle N
def loss (N : ℕ) := (8*(N:ℝ))⁻¹

theorem choice_pos {N : ℕ} (hn : 4 ≤ N) : 0 < (N^4).choose (N^3) :=
  Nat.choose_pos (Nat.pow_le_pow_right (by omega) (by decide))

theorem total_formula {N : ℕ} (hn : 4 ≤ N) :
    (total N : ℝ) = ((N^4).choose (N^3) : ℝ)*(8*N*(8*N+1)) := by
  unfold total copies idle
  push_cast [Nat.cast_sub (by omega : 1 ≤ 8*N), Nat.cast_sub (by omega : 1 ≤ 24*N)]
  ring

theorem total_pos {N : ℕ} (hn : 4 ≤ N) : 0 < (total N : ℝ) := by
  rw [total_formula hn]
  have h := choice_pos hn
  have hp : 0 < N := by omega
  positivity

theorem live_formula {N : ℕ} (hn : 4 ≤ N) :
    (((N^4).choose (N^3) * copies N : ℕ) : ℝ) = active N * total N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [total_formula hn, active, copies]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 8*N)]
  field_simp

theorem loss_formula {N : ℕ} (hn : 4 ≤ N) :
    total N * (1-loss N)^2 = (1+loss N) * (((N^4).choose (N^3) * copies N : ℕ) : ℝ) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [live_formula hn, active, loss]
  field_simp

theorem loss_ok {N : ℕ} (hn : 4 ≤ N) : 0 ≤ loss N ∧ loss N ≤ 1 := by
  have hp : (4:ℝ) ≤ N := by exact_mod_cast hn
  exact ⟨by unfold loss; positivity, inv_le_one_of_one_le₀ (by linarith)⟩

theorem small_input {N : ℕ} (hn : 4 ≤ N) {n : ℝ}
    (h : (N:ℝ)^4 * n = (N:ℝ)^3 * (((N^4).choose (N^3) * copies N : ℕ) : ℝ)) :
    n = active N / N * total N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [live_formula hn] at h
  apply mul_left_cancel₀ (pow_ne_zero 4 hp.ne')
  rw [h]
  field_simp

theorem price_condition {N : ℕ} (hn : 4 ≤ N) {n t C : ℝ}
    (he : n = active N / N * total N)
    (ht : t * n ≤ C * total N * Real.log (1+2*N)) :
    t * active N / N ≤ C * Real.log (1+2*N) := by
  rw [he, ← mul_assoc, ← mul_div_assoc, mul_right_comm C] at ht
  exact le_of_mul_le_mul_right ht (total_pos hn)

theorem severe {N t : ℕ} {u K : ℝ} (hn : 4 ≤ N)
    (hl : u + (((N^4-t).choose (N^3)*copies N : ℕ) : ℝ) ≤
      (((N^4).choose (N^3)*copies N : ℕ) : ℝ))
    (h : K < N * (1-active N + active N *
      (((N^4-t).choose (N^3) : ℝ) / ((N^4).choose (N^3) : ℝ)))) :
    u < (1-K/N) * total N := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hc : 0 < ((N^4).choose (N^3):ℝ) := by exact_mod_cast choice_pos hn
  have h₀ := (div_lt_iff₀' hx).mpr h
  have ht := mul_lt_mul_of_pos_right h₀ (total_pos hn)
  have hi : active N * (((N^4-t).choose (N^3) : ℝ) / ((N^4).choose (N^3) : ℝ)) * total N =
      (((N^4-t).choose (N^3)*copies N : ℕ) : ℝ) := by
    rw [mul_right_comm, ← live_formula hn, Nat.cast_mul, Nat.cast_mul]
    field_simp
  rw [live_formula hn] at hl
  linarith only [ht, hi, hl]

end MathLab.Fill.Stars

