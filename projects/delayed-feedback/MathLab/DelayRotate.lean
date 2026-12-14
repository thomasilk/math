import MathLab.Exceptional
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.TaylorSeries

/-! Rotational symmetry of the scalar response forces entire residue classes of moments to vanish. The proof uses a single primitive root. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem rotate (h : Quasi T) {w : ℂ}
    (hs : ∀ z, response T φ x (w*z) = response T φ x z) :
    ∀ k : ℕ, ∀ z, w^(k+1) * entry T φ ((T^k) x) (w*z) =
      entry T φ ((T^k) x) z := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, zero_add, pow_one]
    apply congrFun
    apply cancel_z (continuous_const.mul
      ((h.entry_diff φ x).continuous.comp (continuous_const.mul continuous_id)))
      (h.entry_diff φ x).continuous
    intro z
    simpa only [response, mul_assoc, mul_left_comm w z, Function.comp_apply,
      id_eq, Pi.mul_apply] using hs z
  | succ k ih =>
    let y := (T^k) x
    simp only [pow_succ' T k, mul_apply_eq_comp]
    apply congrFun
    apply cancel_z (continuous_const.mul
      ((h.entry_diff φ (T y)).continuous.comp (continuous_const.mul continuous_id)))
      (h.entry_diff φ (T y)).continuous
    intro z
    change z * (w^(k+1+1) * entry T φ (T y) (w*z)) = z * entry T φ (T y) z
    have hu : w^(k+1) * φ y = φ y := by simpa only [mul_zero, entry_zero, y] using ih 0
    rw [pow_succ]
    have hv : w^(k+1) * entry T φ y (w*z) = entry T φ y z := ih z
    linear_combination hv - hu - w^(k+1)*(h.step φ y (w*z)) + (h.step φ y z)

theorem sparse (hd : 0 < d) (h : Quasi T)
    {f : ℂ → ℂ} (hs : ∀ z, response T φ x z = f (z^d))
    (k : ℕ) (hk : ¬d ∣ k+1) : φ ((T^k) x) = 0 := by
  let w := exp (2 * ↑Real.pi * I / d)
  have hw : IsPrimitiveRoot w d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hu (z : ℂ) : response T φ x (w*z) = response T φ x z := by
    rw [hs, hs, mul_pow, hw.pow_eq_one, one_mul]
  have hv := rotate h hu k 0
  rw [mul_zero, entry_zero] at hv
  have hn := mt (hw.pow_eq_one_iff_dvd (k+1)).mp hk
  by_contra hb
  exact hn (mul_right_cancel₀ hb (hv.trans (one_mul _).symm))

theorem silent (h : Quasi T) (hz : ∀ k : ℕ, φ ((T^k) x) = 0) :
    ∀ z : ℂ, entry T φ x z = 0 := by
  intro z
  rw [← Complex.taylorSeries_eq_of_entire (h.entry_diff φ x) 0 z]
  simp only [h.entry_jet, hz, mul_zero, smul_zero, tsum_zero]

end MathLab.Delay
