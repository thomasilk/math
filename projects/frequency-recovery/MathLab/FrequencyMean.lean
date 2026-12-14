import MathLab.FrequencyBox

/-!
The actual reading is a finite sequence of averages. A bounded error
on the half-line remains bounded by the same amount after every step.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

def average (m : ℕ) : List ℝ → (ℝ → ℂ) → ℝ → ℂ
  | [], F, t => F t
  | a :: L, F, t =>
    (∑ l ∈ Finset.range m, average m L F (t + a * l)) / m

variable {m : ℕ} {L : List ℝ}

theorem average_error (hm : 0 < m) (hL : ∀ a ∈ L, 0 ≤ a)
    {F G : ℝ → ℂ} {E t : ℝ} (he : ∀ s ≥ t, ‖F s - G s‖ ≤ E) :
    ‖average m L F t - average m L G t‖ ≤ E := by
  induction L generalizing t with
  | nil => exact he t le_rfl
  | cons a L ih =>
    rw [average, average, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
        Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (m : ℝ))]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _l ∈ Finset.range m, E := by
        apply Finset.sum_le_sum
        intro l _
        apply ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
        intro s hs
        exact he s ((le_add_of_nonneg_right
          (mul_nonneg (hL a List.mem_cons_self) (Nat.cast_nonneg _))).trans hs)
      _ = E * m := by simp [mul_comm]

theorem average_const (hm : 0 < m) (z : ℂ) :
    ∀ (L : List ℝ) (t : ℝ), average m L (fun _ => z) t = z := by
  intro L
  induction L with
  | nil => intro t; rfl
  | cons a L ih =>
    intro t
    rw [average]
    simp only [ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ z (Nat.cast_ne_zero.mpr hm.ne')

theorem average_add (m : ℕ) (F G : ℝ → ℂ) (L : List ℝ) (t : ℝ) :
    average m L (fun s => F s + G s) t = average m L F t + average m L G t := by
  induction L generalizing t with
  | nil => rfl
  | cons a L ih =>
    simp only [average, ih, Finset.sum_add_distrib, add_div]

theorem average_tone (m : ℕ) (u : ℝ) (c : ℂ) (L : List ℝ) (t : ℝ) :
    average m L (fun s => c * turn (u * s)) t =
      c * turn (u * t) * response m u L := by
  induction L generalizing t with
  | nil => simp [average, response]
  | cons a L ih =>
    rw [average, response, pulse]
    simp_rw [ih, mul_add u, turn_add, ← mul_assoc u a, turn_nat]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

end MathLab.Frequencies
