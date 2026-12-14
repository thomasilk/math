import MathLab.FrequencySeries

/-!
Repeat the same average with the opposite shifts. A signal with
nonnegative coefficients now contributes a sum of squares. This prevents
cancellation when testing the recovery estimate on a single series.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

open scoped ComplexConjugate

theorem turn_neg (u : ℝ) : turn (-u) = conj (turn u) := by
  rw [turn, turn, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, Complex.ofReal_neg, mul_neg, neg_mul]

theorem response_mirror (m : ℕ) (u : ℝ) (J : List ℝ) :
    response m u (J.map Neg.neg) = conj (response m u J) := by
  induction J with
  | nil => simp [response]
  | cons a J ih =>
    simp only [List.map_cons, response, ih, pulse, map_mul, map_div₀, map_sum,
      map_pow, Complex.conj_natCast, mul_neg, turn_neg]

theorem average_join (m : ℕ) (F : ℝ → ℂ) (J K : List ℝ) (t : ℝ) :
    average m (J ++ K) F t = average m J (average m K F) t := by
  induction J generalizing t with
  | nil => rfl
  | cons a J ih => simp only [List.cons_append, average, ih]

theorem average_uniform {m : ℕ} (hm : 0 < m) {F : ℝ → ℂ} {E : ℝ}
    (h : ∀ s, ‖F s‖ ≤ E) (L : List ℝ) (t : ℝ) :
    ‖average m L F t‖ ≤ E := by
  induction L generalizing t with
  | nil => exact h _
  | cons b L ih =>
    rw [average, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _l ∈ Finset.range m, E := Finset.sum_le_sum (fun _ _ => ih _)
      _ = E * m := by simp [mul_comm]

def positive_sum (c g : ℕ → ℝ) (t : ℝ) := ∑' i, (c i : ℂ) * turn (g i * t)

theorem mirror_identity {m : ℕ} (hm : 0 < m) {c : ℕ → ℝ} (hc : Summable c)
    (hp : ∀ i, 0 ≤ c i) (g : ℕ → ℝ) (J : List ℝ) :
    average m (J.map Neg.neg) (average m J (positive_sum c g)) 0 =
      ((∑' i, c i * ‖response m (g i) J‖ ^ 2 : ℝ) : ℂ) := by
  have ht : Summable (fun i => ‖(c i : ℂ)‖) := by
    simpa only [Complex.norm_real, fun i => Real.norm_of_nonneg (hp i)] using hc
  unfold positive_sum
  rw [← average_join, avg_sum hm _ ht, Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [response_append, response_mirror, Complex.conj_mul', mul_zero, turn_zero, mul_one]
  push_cast
  rfl

theorem mirror_lower {m : ℕ} (hm : 0 < m) {c g : ℕ → ℝ} (hc : Summable c)
    (hp : ∀ i, 0 ≤ c i) (J : List ℝ) {E : ℝ}
    (h : ∀ t, ‖average m J (positive_sum c g) t‖ ≤ E) (i : ℕ) :
    c i * ‖response m (g i) J‖ ^ 2 ≤ E := by
  have ht := average_uniform hm h (J.map Neg.neg) 0
  rw [mirror_identity hm hc hp, Complex.norm_real, Real.norm_eq_abs] at ht
  have hs : Summable (fun j => c j * ‖response m (g j) J‖ ^ 2) := by
    apply Summable.of_nonneg_of_le _ _ hc
    · exact fun j => mul_nonneg (hp j) (sq_nonneg _)
    · exact fun j => mul_le_of_le_one_right (hp j)
        (pow_le_one₀ (norm_nonneg _) (response_le hm _ _))
  exact (hs.le_tsum i (fun j _ => mul_nonneg (hp j) (sq_nonneg _))).trans
    ((le_abs_self _).trans ht)

end MathLab.Frequencies
