import MathLab.DelayRadius
import MathLab.DelayHigh

/-! A fixed polynomial is eventually bounded by an exponential of arbitrarily small positive type. We use this on disks with R^d proportional to the selected exponent. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem poly_bound {d : ℕ} {M δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (ht : M * (d+1).factorial / δ^(d+1) ≤ R) :
    M * R^d ≤ Real.exp (δ*R) := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (δ*R) (by positivity) (d+1))
  apply (le_div_iff₀ (by positivity)).mpr
  have hu := (div_le_iff₀ (by positivity : 0 < δ^(d+1))).mp ht
  calc
    _ = M * (d+1).factorial * R^d := by ring
    _ ≤ R * δ^(d+1) * R^d := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by rw [mul_pow, pow_succ R]; ring

theorem growing {d N : ℕ} {D C B ε R : ℝ}
    (hd : 1 ≤ D) (hc : 1 ≤ C) (he : 0 < ε) (hb : 0 < B) (hr : 0 < R)
    (hn : 1 ≤ (N:ℝ)) (hN : (N:ℝ) = B*R^d)
    (ht : D*C*B*(d+1).factorial / (ε/(4*B))^(d+1) ≤ R) :
    D * (N:ℝ)^2 * (C*N)^N ≤ Real.exp (ε*R^(d+1)) := by
  let δ := ε/(4*B)
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : D * (C*N) ≤ Real.exp (δ*R) := by
    rw [hN]
    convert poly_bound hδ hr ht using 1
    ring
  have hcn := one_le_mul_of_one_le_of_one_le hc hn
  have h1 := (le_mul_of_one_le_right (zero_le_one.trans hd) hcn).trans hu
  have h2 := (le_mul_of_one_le_left (zero_le_one.trans hcn) hd).trans hu
  have h3 := (le_mul_of_one_le_left (Nat.cast_nonneg N) hc).trans h2
  have hc0 := zero_le_one.trans hc
  calc
    _ ≤ Real.exp (δ*R) * (Real.exp (δ*R))^2 * (Real.exp (δ*R))^N := by
      gcongr
    _ = Real.exp (δ*R + 2*(δ*R) + N*(δ*R)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add, pow_two]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 4 * (N:ℝ) * (δ*R) := by
          linarith [le_mul_of_one_le_left (show 0 ≤ δ*R by positivity) hn]
        _ = _ := by rw [hN, pow_succ]; unfold δ; field_simp

end MathLab.Delay
