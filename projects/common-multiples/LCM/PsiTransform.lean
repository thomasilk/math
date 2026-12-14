import LCM.Transfer
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
Mellin transforms of ψ and of the profiles x ↦ ψ(x/u).
The initial identities are on the half-plane of absolute convergence.
-/
noncomputable section
namespace LCM
open Chebyshev MeasureTheory Set ArithmeticFunction Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt Topology

theorem psi_partial (x : ℝ) :
    psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
  have he : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [psi, he]

theorem psi_growth :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, vonMangoldt k) =O[atTop]
      fun n => (n:ℝ) ^ (1:ℝ) := by
  refine IsBigO.of_bound 7 (Eventually.of_forall fun n => ?_)
  have hp := psi_partial (n:ℝ)
  rw [Nat.floor_natCast] at hp
  rw [← hp, Real.norm_of_nonneg (psi_nonneg _), Real.rpow_one,
    Real.norm_of_nonneg (by positivity)]
  exact psi_seven (by positivity)

theorem psi_transform {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ioi (1:ℝ), (psi x : ℂ) * (x:ℂ)^(-s-1)) =
      -logDeriv riemannZeta s / s := by
  have h := LSeries_eq_mul_integral_of_nonneg (fun k => vonMangoldt k) zero_le_one hs
    psi_growth (fun _ => vonMangoldt_nonneg)
  have he : LSeries (fun k => (vonMangoldt k : ℂ)) s = -logDeriv riemannZeta s := by
    rw [logDeriv_apply, ← neg_div]
    exact LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [he] at h
  have h0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  rw [eq_div_iff h0, mul_comm, h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [psi_partial, Complex.ofReal_sum, show -(s+1) = -s-1 by ring]

/-- Passing between a transform starting at one and the usual Mellin
transform is exact when the function vanishes up through one. -/
theorem transform_start (F : ℝ → ℂ) (hF : ∀ x ≤ 1, F x = 0) (s : ℂ) :
    (∫ x in Ioi (1:ℝ), F x * (x:ℂ)^(-s-1)) = mellin F (-s) := by
  unfold mellin
  simp only [smul_eq_mul, mul_comm (F _)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro x hx
    simp [hF x ((le_of_not_gt hx).trans zero_le_one)]
  · intro x hx
    simp [hF x (le_of_not_gt hx)]

theorem profile_transform {s : ℂ} (hs : 1 < s.re) {u : ℝ} (hu : 1 ≤ u) :
    (∫ x in Ioi (1:ℝ), (psi (x/u) : ℂ) * (x:ℂ)^(-s-1)) =
      (u:ℂ)^(-s) * (-logDeriv riemannZeta s / s) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  let F (t : ℝ) : ℂ := psi t
  have hF : ∀ t ≤ 1, F t = 0 := by
    intro t ht
    simp only [F, psi_eq_zero_of_le_one ht, Complex.ofReal_zero]
  have hG : ∀ t ≤ 1, F (t * u⁻¹) = 0 := by
    intro t ht
    apply hF
    rw [← div_eq_mul_inv, div_le_iff₀ hu0, one_mul]
    exact ht.trans hu
  simp_rw [div_eq_mul_inv _ u]
  rw [transform_start (fun t => F (t * u⁻¹)) hG, mellin_comp_mul_right F _ (inv_pos.mpr hu0),
    ← transform_start F hF, ← psi_transform hs, neg_neg, Complex.ofReal_inv]
  rw [Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hu0.le]; exact Real.pi_ne_zero.symm),
    Complex.cpow_neg, smul_eq_mul]

end LCM

