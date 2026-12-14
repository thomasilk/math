import MathLab.Stability
import MathLab.FiniteValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
The precise two-point stability-set criterion of arXiv:2612.04103v2,
Theorem 6.3(i), with the upper limit replaced by the lower limit.
-/
noncomputable section
namespace MathLab
open Topology Set Filter Complex
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T F : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H}

/-- Invert a rank-one update by hand. -/
theorem one_sub_update {R : H →L[ℂ] H} {b : ℂ} (hr : R * R = b • R) (hb : b ≠ 1) :
    IsUnit (1 - R) := by
  let c := (1 - b)⁻¹
  have he : c • R - c • (b • R) = R := by
    rw [smul_smul, ← sub_smul]
    have hc : c - c*b = 1 := by
      rw [← mul_one c, mul_assoc, one_mul, ← mul_sub]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hb.symm)
    rw [hc, one_smul]
  refine isUnit_iff_exists.mpr ⟨1 + c • R, ?_, ?_⟩
  · rw [sub_mul, one_mul, mul_add, mul_one, mul_smul_comm, hr]
    exact sub_eq_iff_eq_add'.mpr (by rw [add_comm _ 1, sub_eq_iff_eq_add.mp he])
  · rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_assoc, hr]
    exact sub_eq_iff_eq_add'.mpr (by rw [add_comm _ 1, sub_eq_iff_eq_add.mp he])

variable [CompleteSpace H]

theorem Quasi.add_iff (h : Quasi T) :
    Quasi (T + φ.smulRight x) ↔ ∀ z, response T φ x z ≠ 1 := by
  constructor
  · intro hu z he
    obtain ⟨hc, hv⟩ := h.eigenvalue he
    exact hu.no_nonzero_eigenvalue hc hv
  intro hn
  apply Quasi.of_invertible
  intro z
  let R := U T z * (z • φ.smulRight x)
  have he (v : H) : R v = (z * φ v) • U T z x := by
    unfold R
    rw [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, map_smul]
  have hr : R * R = response T φ x z • R := by
    ext v
    rw [mul_apply_eq_comp, smul_apply, he (R v), he v, map_smul, smul_eq_mul, smul_smul]
    unfold response entry
    congr 1
    ring
  have hu : 1 - z • (T + φ.smulRight x) = (1 - z • T) * (1 - R) := by
    unfold R
    rw [mul_sub, mul_one, ← mul_assoc, h.U_left, one_mul, smul_add, sub_add_eq_sub_sub]
  rw [hu]
  exact (h.invertible z).mul (one_sub_update hr (hn z))

theorem Quasi.stability_iff (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) (b : ℂ) :
    b ∈ MathLab.stability T (φ.smulRight x) ↔ ∀ z, b * response T φ x z ≠ 1 := by
  change spectralRadius ℂ (T + b • φ.smulRight x) = 0 ↔ _
  rw [← Quasi.iff_radius_zero, scaled_rank_one, h.add_iff]
  simp only [scaled_response]

theorem Quasi.two_of_exp (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H)
    {α a : ℂ} (hα : α ≠ 0) (ha : a ≠ 0)
    (he : ∀ z, response T φ x z = α⁻¹ * (1 - exp (a*z))) :
    MathLab.stability T (φ.smulRight x) = {0, α} := by
  ext b
  rw [h.stability_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hk
    by_cases hb : b = 0
    · exact Or.inl hb
    right
    by_contra hn
    have hu : 1 - α/b ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq hb).mp (Ne.symm hn)))
    apply hk (log (1 - α/b) / a)
    rw [he, mul_div_cancel₀ _ ha, exp_log hu, sub_sub_cancel]
    field_simp
  · rintro (rfl | rfl) z
    · simp
    · rw [he, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
      exact fun he' => exp_ne_zero (a*z) (sub_eq_self.mp he')

/-- The order-one transition, with the optimal slope bound. -/
theorem lowerRate.two_iff (h : lowerRate T ≠ ⊤)
    (φ : H →L[ℂ] ℂ) (x : H) {α : ℂ} (hα : α ≠ 0) :
    MathLab.stability T (φ.smulRight x) = {0, α} ↔
      ∃ a : ℂ, a ≠ 0 ∧ Real.exp 1 * ‖a‖ ≤ (lowerRate T).toReal ∧
        ∀ z, response T φ x z = α⁻¹ * (1 - exp (a*z)) := by
  have ht := lowerRate.finite_quasi h
  constructor
  · intro he
    have hk : α ∈ MathLab.stability T (φ.smulRight x) := by simp [he]
    rw [ht.stability_iff] at hk
    have hn (z : ℂ) : response T φ x z ≠ α⁻¹ := by
      intro hz
      exact hk z (by rw [hz, mul_inv_cancel₀ hα])
    obtain ⟨a, ha, hf⟩ := lowerRate.omitted h φ x (inv_ne_zero hα) hn
    refine ⟨a, ?_, ha, hf⟩
    intro hz
    have hu : MathLab.stability T (φ.smulRight x) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro b
      rw [ht.stability_iff]
      intro z
      simp [hf z, hz]
    have hm : ({0, α} : Set ℂ).Finite := Set.toFinite _
    rw [← he, hu] at hm
    exact Set.infinite_univ hm
  · rintro ⟨a, ha, _, he⟩
    exact ht.two_of_exp φ x hα ha he

#print axioms lowerRate.two_iff
end MathLab
