import MathLab.FrequencyBox

/-!
Dirichlet's simultaneous approximation theorem. Two points land in the
same box among n^d choices, giving a denominator between 1 and n^d.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

variable {n d : ℕ}

def cell (hn : 0 < n) (x : ℝ) : Fin n :=
  ⟨⌊Int.fract x * n⌋₊,
    (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))).mpr
      (mul_lt_of_lt_one_left (by positivity) (Int.fract_lt_one _))⟩

theorem same_cell (hn : 0 < n) {x y : ℝ} (h : cell hn x = cell hn y) :
    |Int.fract x - Int.fract y| < 1 / (n : ℝ) := by
  have he : ⌊Int.fract x * n⌋₊ = ⌊Int.fract y * n⌋₊ := congrArg Fin.val h
  have h₁ := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg n))
  have h₂ := Nat.lt_floor_add_one (Int.fract x * n)
  have h₃ := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg n))
  have h₄ := Nat.lt_floor_add_one (Int.fract y * n)
  rw [he] at h₁ h₂
  rw [lt_div_iff₀ (by positivity), ← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    ← abs_mul, sub_mul, abs_lt]
  constructor <;> linarith

theorem simultaneous (a : Fin d → ℝ) (hn : 0 < n) :
    ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ (n : ℝ) ^ d ∧
      ‖fun i => (q : ℝ) * a i - p i‖ < 1 / (n : ℝ) := by
  let f (k : Fin (n ^ d + 1)) (i : Fin d) := cell hn ((k.val : ℝ) * a i)
  have hcard : Fintype.card (Fin d → Fin n) < Fintype.card (Fin (n ^ d + 1)) := by
    simp
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨b, c, hbc, h⟩ : ∃ b c : Fin (n ^ d + 1), b.val < c.val ∧ f c = f b := by
    rcases lt_or_gt_of_ne hxy with hh | hh
    · exact ⟨x, y, hh, he.symm⟩
    · exact ⟨y, x, hh, he⟩
  let q := (c.val : ℤ) - b.val
  let p (i : Fin d) := ⌊(c.val : ℝ) * a i⌋ - ⌊(b.val : ℝ) * a i⌋
  have hq : 1 ≤ q := by unfold q; omega
  have hb : q ≤ (n : ℤ) ^ d := by
    have hc : c.val ≤ n ^ d := Nat.le_of_lt_succ c.isLt
    have hd : (c.val : ℤ) ≤ (n : ℤ) ^ d := by exact_mod_cast hc
    unfold q
    omega
  refine ⟨q, p, hq, by exact_mod_cast hb, (pi_norm_lt_iff (by positivity)).mpr ?_⟩
  intro i
  have hx := same_cell hn (congrFun h i)
  rw [Real.norm_eq_abs]
  refine lt_of_eq_of_lt ?_ hx
  congr 1
  unfold q p Int.fract
  push_cast
  ring

end MathLab.Frequencies
