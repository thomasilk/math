import MathLab.GridAtom

/-!
Which sampling grids give uniform square-root control from nonpositive
samples? Exactly those with bounded gaps in the fourth roots. The constant
is uniform over all nonnegative discrete measures and all additive centers.
-/
noncomputable section
namespace MathLab.Grid
open Real Example

/-- The numbers u n are the fourth roots of the sample locations. -/
def UniformControl (u : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ → ℝ, Weighted R 1 → (∀ n, R (u n ^ 4) ≤ 0) →
    ∀ z, u 0 ^ 4 ≤ z → √z * R z ≤ C

theorem bounded_gaps_suffice {u : ℕ → ℝ} (h₁ : 1 ≤ u 0) (hm : StrictMono u)
    (hu : ∀ X : ℝ, ∃ n, X < u n ^ 4)
    {D : ℝ} (hD : ∀ n : ℕ, u (n + 1) - u n ≤ D)
    (R : ℝ → ℝ) (hR : Weighted R 1) (hs : ∀ n, R (u n ^ 4) ≤ 0)
    (z : ℝ) (hz : u 0 ^ 4 ≤ z) : √z * R z ≤ 2 * D ^ 2 := by
  classical
  have hp (n : ℕ) : 0 < u n :=
    lt_of_lt_of_le zero_lt_one (h₁.trans (hm.monotone (Nat.zero_le n)))
  have hz' : 0 < z := (pow_pos (hp 0) 4).trans_le hz
  obtain ⟨n, hl, hr⟩ : ∃ n, u n ^ 4 ≤ z ∧ z ≤ u (n + 1) ^ 4 := by
    have h := hu z
    have hm' := Nat.find_spec h
    cases he : Nat.find h with
    | zero => rw [he] at hm'; exact False.elim (hm'.not_ge hz)
    | succ n =>
      have hn : n < Nat.find h := by rw [he]; exact Nat.lt_succ_self n
      rw [he] at hm'
      exact ⟨n, le_of_not_gt (Nat.find_min h hn), hm'.le⟩
  have hlt := hm (Nat.lt_succ_self n)
  have he := hR.below.cell (A := 0) (β := 1) (by norm_num) le_rfl zero_le_one le_rfl
    (hp n) hlt hl hr (by simpa only [zero_mul] using hs n)
    (by simpa only [zero_mul] using hs (n + 1))
  rw [zero_mul, zero_add, mul_one, le_div_iff₀ (sqrt_pos.mpr hz'), mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hlt.le)
    (hD n) 2) (by norm_num))

theorem bounded_gaps_necessary {u : ℕ → ℝ} (h₁ : 1 ≤ u 0) (hm : StrictMono u)
    (h : UniformControl u) : ∃ D : ℝ, ∀ n, u (n + 1) - u n ≤ D := by
  obtain ⟨C, hc⟩ := h
  have hlow (n : ℕ) : 1 ≤ u n := h₁.trans (hm.monotone (Nat.zero_le n))
  have hp (n : ℕ) : 0 < u n := lt_of_lt_of_le zero_lt_one (hlow n)
  refine ⟨max 1 C, fun n => ?_⟩
  by_cases hwidth : 1 ≤ u (n + 1) - u n
  · have hlt := hm (Nat.lt_succ_self n)
    have hxl := pow_pos (hp n) 4
    have hxy := pow_lt_pow_left₀ hlt (hp n).le (by decide : 4 ≠ 0)
    have hs (m : ℕ) : atom (u n ^ 4) (u (n + 1) ^ 4) (u m ^ 4) ≤ 0 := by
      refine atom_outside hxl hxy (one_le_pow₀ (hlow m)) ?_
      rcases le_or_gt m n with hmn | hmn
      · exact Or.inl (pow_le_pow_left₀ (hp m).le (hm.monotone hmn) 4)
      · exact Or.inr (pow_le_pow_left₀ (hp _).le (hm.monotone hmn) 4)
    have hz : u 0 ^ 4 ≤ (u n * u (n + 1)) ^ 2 := by
      rw [show u 0 ^ 4 = (u 0 * u 0) ^ 2 by ring]
      exact pow_le_pow_left₀ (mul_nonneg (hp 0).le (hp 0).le)
        (mul_le_mul (hm.monotone (Nat.zero_le n)) (hm.monotone (Nat.zero_le _))
          (hp 0).le (hp n).le) 2
    exact le_max_of_le_right ((atom_lower (hlow n) hwidth).trans
      (hc _ (weighted_atom hxl hxy) hs _ hz))
  exact le_max_of_le_left (le_of_not_ge hwidth)

theorem mesh_iff {u : ℕ → ℝ} (h₁ : 1 ≤ u 0) (hm : StrictMono u)
    (hu : ∀ X : ℝ, ∃ n, X < u n ^ 4) :
    UniformControl u ↔ ∃ D : ℝ, ∀ n, u (n + 1) - u n ≤ D := by
  refine ⟨bounded_gaps_necessary h₁ hm, ?_⟩
  rintro ⟨D, hD⟩
  exact ⟨2 * D ^ 2, bounded_gaps_suffice h₁ hm hu hD⟩

end MathLab.Grid
