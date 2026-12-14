module

public import MathLab.WaveRatio
public import MathLab.WaveReverse
public import MathLab.CycleLines

/-! The reciprocal variable makes the discrepancy multiplier polynomial.
At every nonzero root it is nonconstant, even with an algebraic phase. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Polynomial

def gain (n : ℕ) (x : ℂ) := aeval x⁻¹ (M n)
def slope (n : ℕ) (x : ℂ) := 1 - (gain n x)⁻¹

variable {x : ℂ} {n : ℕ}

theorem Resonates.gain_ne (h : Resonates n x) : gain n x ≠ 0 := by
  intro he
  have ht := m_eval n h.1
  unfold gain at he
  rw [he,zero_mul] at ht
  exact mul_ne_zero h.ne.1 h.ne.2 ht.symm

theorem Resonates.response (h : Resonates n x) (hn : 0 < n) (d : Delta) :
    d x = gain n x * (d x - rate d x) := by
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (pow_ne_zero 2 h.1)))
  rw [← h.law hn d, ← mul_assoc, mul_comm _ (gain n x),gain,m_eval n h.1]

theorem Resonates.slope (h : Resonates n x) (hn : 0 < n) : Slope x (Waves.slope n x) := by
  intro d
  have hg := h.gain_ne
  have he := h.response hn d
  change d x = gain n x * (d x - d (exp x) / exp x) at he
  have hx := exp_ne_zero x
  unfold Waves.slope
  field_simp at he ⊢
  linear_combination he

theorem Resonates.trans_inv (h : Resonates n x) (hn : 0 < n) (hd : Discrepancy) :
    Transcendental ℚ x⁻¹ := fun hx => h.trans hn hd (by simpa using IsAlgebraic.inv hx)

theorem deg_pos (hn : 0 < n) : (M n).natDegree ≠ 0 := by rw [m_degree];omega

theorem Resonates.slope_ne (h : Resonates n x) (hn : 0 < n) (hd : Discrepancy) :
    Waves.slope n x ≠ 0 := by
  have hn' := deg_pos hn
  have ht : aeval x⁻¹ (M n) ≠ 1 := by
    intro he
    rw [← map_one (aeval (R := ℚ) x⁻¹)] at he
    have hu := transcendental_iff_injective.mp (h.trans_inv hn hd) he
    exact hn' (by rw [hu,natDegree_one])
  exact sub_ne_zero.mpr fun he => ht (inv_eq_one.mp he.symm)

theorem Resonates.gain_fixed_iff (h : Resonates n x) (hn : 0 < n) (hd : Discrepancy)
    (d : Delta) : d (gain n x) = 0 ↔ d x = 0 := by
  have hp : aeval x⁻¹ (derivative (M n)) ≠ 0 := by
    intro he
    rw [← map_zero (aeval (R := ℚ) x⁻¹)] at he
    exact deg_pos hn (derivative_eq_zero.mp (transcendental_iff_injective.mp
      (h.trans_inv hn hd) he))
  rw [gain,d.map_aeval,smul_eq_mul,mul_eq_zero_iff_left hp,d.leibniz_inv,smul_eq_mul]
  simp [h.1]

end MathLab.Waves

