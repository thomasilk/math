import MathLab.FrequencyPigeon

/-!
Any positive average with bounded coefficients of the non-unit steps
shares one near resonance. Allow an arbitrary integer offset at each
reading and an arbitrary finite probability distribution.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {d n : ℕ} {a : Fin d → ℝ} {M : ℝ}

def in_grid (a : Fin d → ℝ) (M t : ℝ) : Prop :=
  ∃ (l : ℤ) (k : Fin d → ℤ), (∀ j, |(k j : ℝ)| ≤ M) ∧
    t = l + ∑ j, (k j : ℝ) * a j

theorem grid_round (hn : 0 < n) (hM : 0 ≤ M) {q : ℤ} {p : Fin d → ℤ}
    (hp : ‖fun i => (q : ℝ) * a i - p i‖ < 1 / (n : ℝ))
    {t : ℝ} (ht : in_grid a M t) :
    ∃ r : ℤ, |(q : ℝ) * t - r| ≤ d * (M * (1 / (n : ℝ))) := by
  obtain ⟨l, k, hk, rfl⟩ := ht
  let r := q * l + ∑ j, k j * p j
  have he : (q : ℝ) * ((l : ℝ) + ∑ j, (k j : ℝ) * a j) - r =
      ∑ j, (k j : ℝ) * ((q : ℝ) * a j - p j) := by
    unfold r
    push_cast
    rw [mul_add, add_sub_add_left_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨r, ?_⟩
  rw [he, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, M * (1 / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hk i) ((pi_norm_lt_iff (by positivity)).mp hp i).le
        (norm_nonneg _) hM
    _ = _ := by simp

theorem lattice_turn (hn : 0 < n) (hM : 0 ≤ M) {q : ℤ} {p : Fin d → ℤ}
    (hp : ‖fun i => (q : ℝ) * a i - p i‖ < 1 / (n : ℝ))
    (hN : 4 * π * (d : ℝ) * M ≤ n) {t : ℝ} (ht : in_grid a M t) :
    ‖turn ((q : ℝ) * t) - 1‖ ≤ 1 / 2 := by
  obtain ⟨r, hr⟩ := grid_round hn hM hp ht
  have he : turn ((q : ℝ) * t) = turn ((q : ℝ) * t - r) := by
    nth_rw 1 [← sub_add_cancel ((q : ℝ) * t) r, turn_add, turn_int, mul_one]
  rw [he]
  refine (turn_dist_le _).trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_)
  field_simp
  linarith only [hN]

theorem one_frequency (a : Fin d → ℝ) (hM : 0 ≤ M) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ (2 + 4 * π * d * M) ^ d ∧
      ∀ t : ℝ, in_grid a M t → ‖turn ((q : ℝ) * t) - 1‖ ≤ 1 / 2 := by
  let n := ⌈1 + 4 * π * (d : ℝ) * M⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have he : 4 * π * (d : ℝ) * M ≤ n :=
    (le_add_of_nonneg_left one_pos.le).trans (Nat.le_ceil _)
  have hb : (n : ℝ) ≤ 2 + 4 * π * (d : ℝ) * M := by
    unfold n
    linarith only [Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 1 + 4 * π * (d : ℝ) * M)]
  obtain ⟨q, p, hq, ht, hp⟩ := simultaneous a hn
  exact ⟨q, hq, ht.trans (pow_le_pow_left₀ (by positivity) hb _),
    fun _ h => lattice_turn hn hM hp he h⟩

end MathLab.Frequencies
