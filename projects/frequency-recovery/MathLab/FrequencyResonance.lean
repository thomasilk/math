import MathLab.FrequencyBox

/-!
When a frequency is close to an integer on every step, a short average
passes almost its entire amplitude.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {m d : ℕ} {u η : ℝ} {a : Fin d → ℝ}

theorem turn_near (u : ℝ) (p : ℤ) (l : ℕ) :
    ‖turn u ^ l - 1‖ ≤ 2 * π * |u - p| * l := by
  have ht : turn u = turn (u - p) := by
    nth_rw 1 [← sub_add_cancel u (p : ℝ), turn_add, turn_int, mul_one]
  rw [ht, ← turn_nat]
  refine (turn_dist_le _).trans_eq ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l), ← mul_assoc]

theorem pulse_near (hm : 0 < m) (hη : 0 ≤ η) (p : ℤ) (hp : |u - p| ≤ η) :
    ‖pulse m u - 1‖ ≤ 2 * π * η * m := by
  have he : pulse m u - 1 = (∑ l ∈ Finset.range m, (turn u ^ l - 1)) / m := by
    simp only [pulse, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rw [sub_div, div_self (Nat.cast_ne_zero.mpr hm.ne')]
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ Finset.range m, 2 * π * η * m := by
      apply Finset.sum_le_sum
      intro l hl
      refine (turn_near u p l).trans ?_
      gcongr
      exact (Finset.mem_range.mp hl).le
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem response_near (hm : 0 < m) (hη : 0 ≤ η) (L : List ℝ)
    (hl : ∀ b ∈ L, ∃ p : ℤ, |u * b - p| ≤ η) :
    ‖response m u L - 1‖ ≤ L.length * (2 * π * η * m) := by
  induction L with
  | nil => simp [response]
  | cons b L ih =>
    obtain ⟨p, hp⟩ := hl b List.mem_cons_self
    have h₁ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rw [response, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (pulse m (u * b)) _).trans
      (add_le_add ?_ (pulse_near hm hη p hp))
    rw [← mul_sub_one, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pulse_le hm _)).trans h₁

theorem repeated_length (L : List ℝ) (r : ℕ) :
    (repeated r L).length = r * L.length := by
  induction r with
  | zero => simp [repeated]
  | succ r ih =>
    rw [show repeated (r+1) L = L ++ repeated r L by simp [repeated, List.replicate_succ],
        List.length_append, ih, add_mul, one_mul, add_comm]

theorem discrete_near (hm : 0 < m) (hη : 0 ≤ η) (q : ℤ) (p : Fin d → ℤ)
    (hp : ‖fun i => (q : ℝ) * a i - p i‖ ≤ η) :
    ‖response m q (repeated d (steps a)) - 1‖ ≤
      ((d : ℝ) * (d + 1) * (2 * π)) * η * m := by
  have hl : ∀ b ∈ repeated d (steps a), ∃ n : ℤ, |(q : ℝ) * b - n| ≤ η := by
    intro b hb
    obtain ⟨K, hK, hbK⟩ := List.mem_flatten.mp hb
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hK
    rcases List.mem_cons.mp hbK with rfl | hbK
    · exact ⟨q, by simpa using hη⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hbK
    exact ⟨p i, by simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hη).mp hp i⟩
  refine (response_near hm hη _ hl).trans_eq ?_
  simp only [repeated_length, steps, List.length_cons, List.length_ofFn, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

end MathLab.Frequencies
