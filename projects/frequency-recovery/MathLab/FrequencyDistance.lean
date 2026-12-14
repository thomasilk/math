import MathLab.FrequencyBox

/-!
Large response forces simultaneous approximation. Multiplying the
distances by the response first avoids every division by a small sine.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {d m : ℕ} {a : Fin d → ℝ} {κ H L : ℝ}

def Lower (a : Fin d → ℝ) (L κ : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H →
    ∀ p : Fin d → ℤ, (L * H) ^ (-κ) ≤ ‖fun i => (q : ℝ) * a i - p i‖

theorem Lower.both (hl : Lower a L κ) (hH : 1 ≤ H) (q : ℤ) (hq : q ≠ 0)
    (hb : |(q : ℝ)| ≤ H) (p : Fin d → ℤ) :
    (L * H) ^ (-κ) ≤ ‖fun i => (q : ℝ) * a i - p i‖ := by
  rcases lt_or_gt_of_ne hq with h | h
  · have hh := hl H hH (-q) (by omega)
      (by rw [Int.cast_neg]; exact (neg_le_abs _).trans hb) (-p)
    have he : (fun i => ((-q : ℤ) : ℝ) * a i - ((-p) i : ℝ)) =
        -(fun i => (q : ℝ) * a i - p i) := by
      funext i
      simp only [Pi.neg_apply, Int.cast_neg]
      ring
    rwa [he, norm_neg] at hh
  · exact hl H hH q h ((le_abs_self _).trans hb) p

theorem rounded_pair (hm : 0 < m) (u : ℝ) (a : Fin d → ℝ) :
    2 * (m : ℝ) * ‖response m u (steps a)‖ *
        ‖fun i => (round u : ℝ) * a i - (round (u * a i) : ℝ)‖ ≤ 1 + ‖a‖ := by
  let B := 2 * (m : ℝ) * ‖response m u (steps a)‖
  have hb : 0 ≤ B := by unfold B; positivity
  have h₀ : B * |u - round u| ≤ 1 := by
    simpa only [mul_one] using response_dist hm u
      (show (1 : ℝ) ∈ steps a from List.mem_cons_self)
  change B * _ ≤ _
  rw [← Real.norm_of_nonneg hb, ← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have ha : a i ∈ steps a :=
    List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have h₁ : B * |u * a i - round (u * a i)| ≤ 1 := response_dist hm u ha
  have hi : |a i| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hb, Real.norm_eq_abs]
  calc
    _ = B * |(u * a i - round (u * a i)) - (u - round u) * a i| := by
      congr 2
      ring
    _ ≤ B * (|u * a i - round (u * a i)| + |(u - round u) * a i|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hb
    _ ≤ 1 + ‖a‖ := by
      rw [mul_add, abs_mul, ← mul_assoc]
      exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) h₀).trans hi)

theorem round_bound (u : ℝ) : |(round u : ℝ)| ≤ 1 + |u| := by
  have ht := abs_sub (u - round u) u
  rw [sub_right_comm, sub_self, zero_sub, abs_neg] at ht
  linarith only [ht, abs_sub_round u]

end MathLab.Frequencies
