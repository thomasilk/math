import MathLab.FrequencyLattice

/-!
The chosen frequency simultaneously obstructs every convex average on
the given lattice, regardless of the number or placement of its points.
-/
noncomputable section
namespace MathLab.Frequencies
open Real


def sample (q : ℤ) (t : ℝ) : ℝ := (turn ((q : ℝ) * t)).re / q

theorem grid_barrier {d : ℕ} (a : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ (2 + 4 * π * d * M) ^ d ∧
      ∀ (k : ℕ) (p t : Fin k → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, in_grid a M (t i)) →
        1 / (2 * (2 + 4 * π * d * M) ^ d) ≤ ∑ i, p i * sample q (t i) := by
  obtain ⟨q, hq, hb, h⟩ := one_frequency a hM
  have hp : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq' := zero_lt_one.trans_le hp
  refine ⟨q, hq, hb, ?_⟩
  intro k p t h₁ h₂ h₃
  have he (i : Fin k) : 1 / 2 ≤ (turn ((q : ℝ) * t i)).re := by
    have hh := h (t i) (h₃ i)
    rw [norm_sub_rev] at hh
    have hu := (Complex.re_le_norm _).trans hh
    rw [Complex.sub_re, Complex.one_re] at hu
    linarith
  calc
    _ ≤ 1 / (2 * (q : ℝ)) := one_div_le_one_div_of_le (by positivity) (by gcongr)
    _ = ∑ i, p i * (1 / (2 * (q : ℝ))) := by rw [← Finset.sum_mul, h₂, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (h₁ i)
      rw [sample, show 1 / (2 * (q : ℝ)) = 1 / 2 / q by field_simp]
      exact div_le_div_of_nonneg_right (he i) hq'.le

end MathLab.Frequencies
