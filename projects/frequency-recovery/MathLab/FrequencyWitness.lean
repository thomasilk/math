import MathLab.FrequencyMirror
import MathLab.FrequencySquareRate

/-!
Pack arbitrarily bad individual tests into one fixed series. Each test
gets a geometric share of the total first moment. Uniformity in the
starting point lets the reflected average recover that share.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {d : ℕ} {a : Fin d → ℝ} {σ : ℝ} {g : ℕ → ℝ}

def shares (g : ℕ → ℝ) (i : ℕ) := (1 / 2 : ℝ) ^ i / g i

theorem shares_pos (hg : ∀ i, 1 ≤ g i) (i : ℕ) : 0 < shares g i := by
  have := hg i
  unfold shares
  positivity

theorem shares_sum (hg : ∀ i, 1 ≤ g i) : Summable (shares g) := by
  apply Summable.of_nonneg_of_le (fun i => (shares_pos hg i).le) _
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact fun i => div_le_self (by positivity) (hg i)

theorem shares_weight (hg : ∀ i, 1 ≤ g i) (s : ℝ) (hs : s < 1) :
    Summable (weight g (fun i => (shares g i : ℂ)) s) := by
  have hh := (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right 2
  refine Summable.of_nonneg_of_le (fun _ => by unfold weight; positivity) ?_ hh
  intro i
  have hi := hg i
  have hp := zero_lt_one.trans_le hi
  rw [weight, Complex.norm_real, Real.norm_of_nonneg (shares_pos hg i).le, abs_of_pos hp]
  have h₁ := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + g i by linarith) hs.le
  rw [Real.rpow_one] at h₁
  calc
    _ ≤ shares g i * (2 * g i) :=
      mul_le_mul_of_nonneg_left (by linarith) (shares_pos hg i).le
    _ = _ := by unfold shares; field_simp

theorem sequence_bound (h : Recover a) (hs : 0 < σ) (hd : σ < (d : ℝ))
    (hg : ∀ i, 1 ≤ g i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ i : ℕ,
      shares g i * ‖response m (g i) (repeated d (steps a))‖ ^ 2 ≤ C / (m : ℝ) ^ σ := by
  have hgap (i : ℕ) : 1 ≤ |g i| := (hg i).trans (le_abs_self _)
  obtain ⟨C, hC, hc⟩ := h σ 1 hs hd one_pos g (fun i => (shares g i : ℂ)) hgap
    (fun s _ h' => shares_weight hg s h')
  refine ⟨C, hC, ?_⟩
  intro m hm i
  refine mirror_lower hm (shares_sum hg) (fun j => (shares_pos hg j).le) _ ?_ i
  intro t
  have ht := hc m hm t 0 0 (positive_sum (shares g) g)
    (fun x _ => by simp [positive_sum, mixture])
  simpa only [zero_add, sub_zero] using ht

theorem Recover.square (h : Recover a) (hs : 0 < σ) (hd : σ < (d : ℝ)) :
    SquareRate a σ := by
  by_contra hb
  unfold SquareRate at hb
  push Not at hb
  have bad (i : ℕ) := hb ((i : ℝ) * 2 ^ i) (by positivity)
  choose m hm g hg he using bad
  obtain ⟨C, hC, hc⟩ := sequence_bound h hs hd hg
  obtain ⟨i, hi⟩ := exists_nat_gt C
  have hh := hc (m i) (hm i) i
  have hp := shares_pos hg i
  have hw := mul_lt_mul_of_pos_left (he i) hp
  have hgi := zero_lt_one.trans_le (hg i)
  have heq : shares g i * ((i : ℝ) * 2 ^ i * g i) = i := by
    unfold shares
    rw [one_div, inv_pow]
    field_simp
  rw [heq, mul_left_comm] at hw
  have ht := hm i
  rw [le_div_iff₀ (by positivity), mul_comm] at hh
  exact hi.not_ge (hw.le.trans hh)

theorem recover_iff (hd : 0 < d) (ha : ∀ i, 0 ≤ a i) : Recover a ↔ Good a := by
  refine ⟨fun h => (good_iff_rates hd).mpr ?_, fun h => h.recover ha⟩
  exact fun σ hs he => (square_rate_iff hs he.le).mp (h.square hs he)

end MathLab.Frequencies
