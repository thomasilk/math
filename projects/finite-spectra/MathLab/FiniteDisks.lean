import MathLab.DiskBounds
import MathLab.RateLimit

/-!
For any finite lower limit, disk radii proportional to the selected
exponents already suffice to make the logarithmic growth subquadratic.
-/
noncomputable section
namespace MathLab
open Topology Set Filter
theorem eventual_disk_bound {D C δ : ℝ} (hd : 0 ≤ D) (hc : 1 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, D * (q:ℝ)^2 * (C*q)^q ≤ Real.exp (2*δ*q^2) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually (eventually_ge_atTop ((D+2)/δ)),
    hn.eventually (eventually_ge_atTop (2*C/δ^2)),
    hn.eventually (eventually_ge_atTop 1)] with q hq hq' hq1
  have ht := (div_le_iff₀ hδ).mp hq
  have hu := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hq'
  have he (v : ℝ) : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  have hw : C * q ≤ Real.exp (δ*q) := by
    have hg := Real.pow_div_factorial_le_exp (δ*q) (by positivity) 2
    norm_num [Nat.factorial] at hg
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) q)]
  have hc0 := zero_le_one.trans hc
  calc
    _ ≤ Real.exp D * (Real.exp (q:ℝ))^2 * (Real.exp (δ*q))^q := by
      exact mul_le_mul (mul_le_mul (he _) (pow_le_pow_left₀ (by positivity) (he _) _)
        (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hw _)
          (by positivity) (by positivity)
    _ = Real.exp (D+2*q+q*(δ*q)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add, pow_two]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) q),
        le_mul_of_one_le_right hd hq1]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

theorem lowerRate.finite_thin (h : lowerRate T ≠ ⊤)
    (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ) : Thin (fun z => response T φ x z - c) := by
  intro ε hε A hA M
  let D := A * (2 * ‖φ‖ * ‖x‖ + ‖c‖)
  let C := max 1 ‖T‖
  let r := (lowerRate T).toReal + 1
  let L := 1/(2*r)
  have hr : 1 ≤ r := by unfold r; linarith [ENNReal.toReal_nonneg (a := lowerRate T)]
  have hr0 : 0 < r := by linarith
  have hl : 0 < L := by unfold L; positivity
  have hlr : L*r ≤ 1/2 := by unfold L; field_simp; exact le_rfl
  have hl1 : L ≤ 1 := by unfold L; exact (div_le_one (by linarith)).mpr (by linarith)
  have ht : (lowerRate T).toReal < r := lt_add_one _
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 1 ≤ C := le_max_left _ _
  let δ := ε*L^2/2
  have hδ : 0 < δ := by unfold δ; positivity
  have hf := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (max 1 M / L))
  obtain ⟨q, ⟨hq, hq'⟩, hb⟩ :=
    lowerRate.disks h ht hl hlr (hf.and (eventual_disk_bound hD hC hδ))
  have hg : max 1 M < L * q := by rw [mul_comm]; exact (div_lt_iff₀ hl).mp hq
  have hR : 1 ≤ L * q := (le_max_left _ _).trans hg.le
  have hqL : L * q ≤ (q : ℝ) := mul_le_of_le_one_left (by positivity) hl1
  refine ⟨L*q, (le_max_right _ _).trans_lt hg, fun z hz => ?_⟩
  have hu := (lowerRate.finite_quasi h).disk hR hC (le_max_right _ _) hb z hz.le
  have hu' : ‖U T z‖ ≤ 2*q * (C*q)^q := hu.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by have := zero_le_one.trans hC; positivity)
      (mul_le_mul_of_nonneg_left hqL (zero_le_one.trans hC)) _) (by positivity))
  have ha := observation_bound (hR.trans hqL) hC (le_refl (q : ℝ)) φ x c z (hz.le.trans hqL) hu'
  calc
    _ ≤ D * (q:ℝ)^2 * (C*q)^q := by
      simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left ha hA.le
    _ ≤ Real.exp (2*δ*q^2) := hq'
    _ = _ := by unfold δ; congr 1; ring

end MathLab
