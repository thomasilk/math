import MathLab.GridSharp

/-!
For a fixed gap a single atom placed at 1 realizes the chord error exactly
and gives nonpositive residuals outside the gap, on scales at least 1.
-/
noncomputable section
namespace MathLab.Grid.Example
open Real Finset

def atom (x y z : ℝ) : ℝ :=
  secant x y * (1 - 1 / z)⁺ - log z - (secant x y * (1 - 1 / x) - log x)

theorem weighted_atom {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Weighted (atom x y) 1 := by
  refine ⟨fun n => if n = 1 then secant x y else 0,
    secant x y * (1 - 1 / x) - log x, ?_, ?_⟩
  · intro n
    dsimp only
    split
    · exact hx.le.trans (secant_bounds hx hxy).1
    · exact le_rfl
  · intro A z hz hA
    simp only [atom, one_mul, ite_mul, zero_mul, sum_ite_eq', mem_Icc, le_refl,
      true_and, Nat.cast_one, div_one]
    by_cases h : 1 ≤ A
    · rw [ite_eq_left h]
    · have hlt : z < 1 := lt_of_not_ge fun h' =>
        h ((Nat.le_floor (by simpa only [Nat.cast_one] using h')).trans hA)
      have h' : 1 - 1 / z ≤ 0 := by rw [sub_nonpos, one_le_div hz]; exact hlt.le
      rw [ite_eq_right h, posPart_def, sup_eq_right.mpr h', mul_zero]

theorem atom_eq {x y z : ℝ} (hz : 1 ≤ z) :
    atom x y z = secant x y * (1 / x - 1 / z) + (log x - log z) := by
  have hp : 0 < z := by linarith
  rw [atom, posPart_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hz)))]
  ring

theorem atom_outside {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hz : 1 ≤ z)
    (hout : z ≤ x ∨ y ≤ z) : atom x y z ≤ 0 := by
  rw [atom_eq hz]
  have hy := hx.trans hxy
  have hzp : 0 < z := by linarith
  obtain ⟨hl, hr⟩ := secant_bounds hx hxy
  rcases hout with h | h
  · rcases h.eq_or_lt with rfl | h
    · simp
    have hu := (secant_bounds hzp h).2
    have hd := sub_pos.mpr (one_div_lt_one_div_of_lt hzp h)
    have h₁ := (div_le_iff₀ hd).mp hu
    have h₂ := mul_le_mul_of_nonneg_right hl hd.le
    linarith only [h₁, h₂]
  · have hs : secant x y * (1 / x - 1 / y) = log y - log x := by
      exact div_mul_cancel₀ _ (sub_pos.mpr (one_div_lt_one_div_of_lt hx hxy)).ne'
    rcases h.eq_or_lt with rfl | h
    · linarith only [hs]
    have h₁ := (secant_bounds hy h).1
    have hd := sub_pos.mpr (one_div_lt_one_div_of_lt hy h)
    have h₂ := (le_div_iff₀ hd).mp (hr.trans h₁)
    linarith only [hs, h₂]

/-- Every gap of fourth-root width at least one can force an error
at least that width after square-root scaling. -/
theorem atom_lower {a b : ℝ} (ha : 1 ≤ a) (hab : 1 ≤ b - a) :
    b - a ≤ √((a * b) ^ 2) * atom (a ^ 4) (b ^ 4) ((a * b) ^ 2) := by
  have ha' : 0 < a := by linarith
  have hb : 1 ≤ b := by linarith
  have hb' : a < b := by linarith
  have hmul : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  rw [atom_eq (one_le_pow₀ hmul), geometric_value ha' hb', sqrt_sq (by linarith)]
  refine le_trans ?_ (geometric_lower ha' hb')
  have hd : 2 * a * (b - a) ≥ b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab)]
  have he : a ^ 2 + b ^ 2 ≤ 4 * a * b * (b - a) := by
    nlinarith only [mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ b),
      pow_le_pow_left₀ ha'.le hb'.le 2]
  rw [sq (b - a), ← mul_assoc, div_mul_eq_mul_div]
  exact le_mul_of_one_le_left (by linarith) ((one_le_div (by positivity)).mpr he)

end MathLab.Grid.Example
