import MathLab.LogChord
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Algebra.Order.Floor.Ring

/-!
The variable of interpolation is the reciprocal of the scale. In that
variable, a nonnegative sum of positive parts of affine functions is convex.
This proof works for arbitrary weights with no number-theoretic hypotheses.
-/
noncomputable section
namespace MathLab.Grid
open Real Finset

/-- R plus alpha times log lies below its chords in reciprocal coordinates. -/
def BelowChords (R : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, 0 < x → x < y → x ≤ z → z ≤ y →
    let w := leftWeight x y z
    R z + α * log z ≤ w * (R x + α * log x) + (1 - w) * (R y + α * log y)

/-- A positive discrete measure on the natural numbers, smoothed with
a ramp in the reciprocal variable and centered by a logarithm. -/
def Weighted (R : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ (f : ℕ → ℝ) (C : ℝ), (∀ n, 0 ≤ f n) ∧
    ∀ (A : ℕ) (z : ℝ), 0 < z → ⌊z⌋₊ ≤ A →
      R z = ∑ n ∈ Icc 1 A, f n * (1 / (n : ℝ) - 1 / z)⁺ - α * log z - C

theorem weights {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hxz : x ≤ z) (hzy : z ≤ y) :
    let w := leftWeight x y z
    0 ≤ w ∧ 0 ≤ 1 - w ∧ w * (1 / x) + (1 - w) * (1 / y) = 1 / z := by
  have hy := hx.trans hxy
  have hz := hx.trans_le hxz
  have hd := sub_pos.mpr hxy
  have h₁ := sub_nonneg.mpr hxz
  have h₂ := sub_nonneg.mpr hzy
  dsimp only [leftWeight]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [show 1 - x * (y - z) / (z * (y - x)) = y * (z - x) / (z * (y - x)) by
        field_simp; ring]
    positivity
  · field_simp
    ring

theorem hinge {w u v t : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ 1 - w)
    (he : w * u + (1 - w) * v = t) (p : ℝ) :
    (p - t)⁺ ≤ w * (p - u)⁺ + (1 - w) * (p - v)⁺ := by
  rw [posPart_def]
  apply sup_le
  · have h₁ := mul_le_mul_of_nonneg_left (le_sup_left : p - u ≤ (p - u) ⊔ 0) hw
    have h₂ := mul_le_mul_of_nonneg_left (le_sup_left : p - v ≤ (p - v) ⊔ 0) hw'
    rw [posPart_def, posPart_def]
    linarith only [he, h₁, h₂]
  · exact add_nonneg (mul_nonneg hw (by rw [posPart_def]; exact le_sup_right))
      (mul_nonneg hw' (by rw [posPart_def]; exact le_sup_right))

theorem Weighted.below {R : ℝ → ℝ} {α : ℝ} (h : Weighted R α) : BelowChords R α := by
  obtain ⟨f, C, hf, he⟩ := h
  intro x y z hx hxy hxz hzy
  obtain ⟨hw, hw', hwz⟩ := weights hx hxy hxz hzy
  let w := leftWeight x y z
  let S (v : ℝ) := ∑ n ∈ Icc 1 ⌊y⌋₊, f n * (1 / (n : ℝ) - 1 / v)⁺
  have hs : S z ≤ w * S x + (1 - w) * S y := by
    unfold S
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    refine (mul_le_mul_of_nonneg_left (hinge hw hw' hwz (1 / (n : ℝ))) (hf n)).trans_eq ?_
    unfold w
    ring
  dsimp only
  rw [he ⌊y⌋₊ z (hx.trans_le hxz) (Nat.floor_mono hzy),
    he ⌊y⌋₊ x hx (Nat.floor_mono hxy.le), he ⌊y⌋₊ y (hx.trans hxy) le_rfl]
  unfold S w at hs
  linarith only [hs]

/-- Every nonnegative multiple of a power with exponent between -1 and 0
is concave in the reciprocal variable. -/
theorem power_bound {x y z β : ℝ} (hx : 0 < x) (hxy : x < y) (hxz : x ≤ z)
    (hzy : z ≤ y) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    let w := leftWeight x y z
    w * x ^ (β - 1) + (1 - w) * y ^ (β - 1) ≤ z ^ (β - 1) := by
  have hy := hx.trans hxy
  have hz := hx.trans_le hxz
  obtain ⟨hw, hw', he⟩ := weights hx hxy hxz hzy
  have hg := (concaveOn_rpow (p := 1 - β) (by linarith) (by linarith)).2
    (show 1 / x ∈ Set.Ici 0 by exact one_div_nonneg.mpr hx.le)
    (show 1 / y ∈ Set.Ici 0 by exact one_div_nonneg.mpr hy.le) hw hw' (by ring)
  dsimp only [smul_eq_mul] at hg
  rw [he, one_div, one_div, one_div, inv_rpow hx.le, inv_rpow hy.le, inv_rpow hz.le,
    ← rpow_neg hx.le, ← rpow_neg hy.le, ← rpow_neg hz.le, neg_sub] at hg
  exact hg

/-- Interpolation with the sharp uniform additive error, for a general cell. -/
theorem BelowChords.cell {R : ℝ → ℝ} {α A β a b z : ℝ} (hR : BelowChords R α)
    (hα : 0 ≤ α) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (ha : 0 < a) (hab : a < b) (haz : a ^ 4 ≤ z) (hzb : z ≤ b ^ 4)
    (hleft : R (a ^ 4) ≤ A * (a ^ 4) ^ (β - 1))
    (hright : R (b ^ 4) ≤ A * (b ^ 4) ^ (β - 1)) :
    R z ≤ A * z ^ (β - 1) + 2 * α * (b - a) ^ 2 / √z := by
  have hx : 0 < a ^ 4 := by positivity
  have hz := hx.trans_le haz
  have hxy : a ^ 4 < b ^ 4 := by gcongr
  obtain ⟨hw, hw', _⟩ := weights hx hxy haz hzb
  have hpow := mul_le_mul_of_nonneg_left (power_bound hx hxy haz hzb hβ hβ') hA
  have hchord := hR hx hxy haz hzb
  have hl := mul_le_mul_of_nonneg_left hleft hw
  have hr := mul_le_mul_of_nonneg_left hright hw'
  have hg := log_chord ha hab (sqrt_pos.mpr hz)
  dsimp only at hg
  rw [sq_sqrt hz.le, mul_comm, ← le_div_iff₀ (sqrt_pos.mpr hz)] at hg
  have hlog := mul_le_mul_of_nonneg_left hg hα
  rw [← mul_div_assoc, show α * (2 * (b - a) ^ 2) = 2 * α * (b - a) ^ 2 by ring] at hlog
  dsimp only at hpow hchord
  linarith only [hpow, hchord, hl, hr, hlog]

end MathLab.Grid
