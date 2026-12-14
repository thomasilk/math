import MathLab.FactorialBlocks
import MathLab.LiminfPower

/-!
Large disks inferred from individual small powers, without any bound
on intermediate powers other than that given by the operator norm.
-/
noncomputable section
namespace MathLab
open Topology Set Filter
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

theorem Quasi.disk (h : Quasi T) {R C : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C) (ht : ‖T‖ ≤ C)
    {q : ℕ} (htq : R^q * ‖T ^ q‖ ≤ 1/2) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖U T z‖ ≤ 2*q * (C*R)^q := by
  let a := z • T
  have hr := one_le_mul_of_one_le_of_one_le hC hR
  have hp : ‖a ^ q‖ ≤ 1/2 := by
    unfold a
    rw [smul_pow, norm_smul, Complex.norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (norm_nonneg _)).trans htq
  have hu : (1 - a) * U T z = 1 := h.U_left z
  have he : U T z - a ^ q * U T z = ∑ i ∈ Finset.range q, a ^ i := by
    calc
      _ = (1 - a ^ q) * U T z := by rw [sub_mul, one_mul]
      _ = (∑ i ∈ Finset.range q, a ^ i) * (1-a) * U T z := by rw [geom_sum_mul_neg]
      _ = _ := by rw [mul_assoc, hu, mul_one]
  have ha : ‖a‖ ≤ C * R := by
    unfold a
    rw [norm_smul, mul_comm]
    exact mul_le_mul ht hz (norm_nonneg _) (zero_le_one.trans hC)
  have hs : ‖∑ i ∈ Finset.range q, a ^ i‖ ≤ (q : ℝ) * (C*R) ^ q := by
    refine (norm_sum_le _ _).trans ?_
    have hb := Finset.sum_le_card_nsmul (Finset.range q) (fun i => ‖a ^ i‖) ((C*R) ^ q)
      (fun i hi => (op_power_bound hr ha i).trans (pow_le_pow_right₀ hr (Finset.mem_range.mp hi).le))
    simpa only [Finset.card_range, nsmul_eq_mul] using hb
  have hg := norm_sub_norm_le (U T z) (a^q * U T z)
  rw [he] at hg
  have hi := (norm_mul_le (a ^ q) (U T z)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  linarith

omit [CompleteSpace H] in
theorem observation_bound {R C : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    {q : ℕ} (hqr : (q : ℝ) ≤ R)
    (φ : H →L[ℂ] ℂ) (x : H) (c z : ℂ) (hz : ‖z‖ ≤ R)
    (hU : ‖U T z‖ ≤ 2*q * (C*R)^q) :
    ‖response T φ x z - c‖ ≤
      (2 * ‖φ‖ * ‖x‖ + ‖c‖) * R^2 * (C*R)^q := by
  have hr := one_le_mul_of_one_le_of_one_le hC hR
  have hr0 := zero_le_one.trans hR
  have ha : ‖response T φ x z‖ ≤ (2 * ‖φ‖ * ‖x‖) * R^2 * (C*R)^q := by
    have hu := hU.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqr (by norm_num : (0:ℝ) ≤ 2))
      (pow_nonneg (zero_le_one.trans hr) _))
    unfold response entry
    rw [norm_mul]
    calc
      _ ≤ R * (‖φ‖ * (2*R * (C*R)^q * ‖x‖)) :=
        mul_le_mul hz ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (((U T z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
          (norm_nonneg _))) (norm_nonneg _) hr0
      _ = _ := by ring
  have hb : ‖c‖ ≤ ‖c‖ * (R^2 * (C*R)^q) :=
    le_mul_of_one_le_right (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (one_le_pow₀ hr))
  linarith [norm_sub_le (response T φ x z) c]

theorem disk_exp_bound {D C R : ℝ} (hd : 0 ≤ D) (hc : 1 ≤ C) (hr : 1 ≤ R)
    {q : ℕ} (hq : 1 ≤ (q : ℝ)) :
    D * R^2 * (C*R)^q ≤ Real.exp ((D+2+C)*q*R) := by
  have hr0 := zero_le_one.trans hr
  have hc0 := zero_le_one.trans hc
  have he (v : ℝ) : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  calc
    _ ≤ Real.exp D * (Real.exp R)^2 * (Real.exp (C*R))^q := by
      exact mul_le_mul (mul_le_mul (he _) (pow_le_pow_left₀ hr0 (he _) _) (by positivity)
        (by positivity)) (pow_le_pow_left₀ (by positivity) (he _) _) (by positivity) (by positivity)
    _ = Real.exp (D+2*R+q*(C*R)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add, pow_two]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ha : D ≤ D*q*R := (le_mul_of_one_le_right hd hq).trans
        (le_mul_of_one_le_right (by positivity) hr)
      linarith [le_mul_of_one_le_left hr0 hq]

theorem lowerRate.thin (h : lowerRate T = 0)
    (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ) : Thin (fun z => response T φ x z - c) := by
  intro ε hε A hA L
  let D := A * (2 * ‖φ‖ * ‖x‖ + ‖c‖)
  let C := max 1 ‖T‖
  let B := max 1 ((D+2+C)/ε)
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 1 ≤ C := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨N, hN⟩ := exists_nat_gt L
  obtain ⟨q, hq, hb⟩ := lowerRate.small h B (by linarith) N
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hqR : (q : ℝ) ≤ B*q := le_mul_of_one_le_left (by positivity) hB
  have hR := hq1.trans hqR
  have hL : L < B*q := (hN.trans (by exact_mod_cast hq : (N:ℝ) < q)).trans_le hqR
  refine ⟨B*q, hL, fun z hz => ?_⟩
  have ha := observation_bound hR hC hqR φ x c z hz.le
    ((lowerRate.quasi h).disk hR hC (le_max_right _ _) hb z hz.le)
  calc
    _ ≤ D * (B*q)^2 * (C*(B*q))^q := by
      simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left ha hA.le
    _ ≤ Real.exp ((D+2+C)*q*(B*q)) := disk_exp_bound hD hC hR hq1
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ht : D+2+C ≤ B*ε := (div_le_iff₀ hε).mp (le_max_right _ _)
      calc
        _ ≤ (B*ε)*q*(B*q) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ht (by positivity)) (by linarith)
        _ = _ := by ring

end MathLab
