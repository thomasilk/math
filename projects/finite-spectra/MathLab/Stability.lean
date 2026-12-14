import MathLab.LowerDichotomy
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
Scalar stability sets of rank-one perturbations. A single exceptional
nonzero scalar is impossible if the lower limit is zero.
-/
noncomputable section
namespace MathLab
open Topology Set Filter Polynomial Module

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {T : A}

theorem Quasi.iff_radius_zero : Quasi T ↔ spectralRadius ℂ T = 0 := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  constructor
  · intro ht
    simpa using tendsto_nhds_unique h (ENNReal.tendsto_ofReal ht)
  · intro he
    rw [he] at h
    have hu := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    unfold Quasi
    simpa only [Function.comp_def, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hu

theorem Quasi.of_invertible (h : ∀ z : ℂ, IsUnit (1 - z • T)) : Quasi T := by
  rw [Quasi.iff_radius_zero, spectralRadius_eq_of_unital]
  apply le_antisymm _ (by exact bot_le)
  apply iSup₂_le
  intro z hz
  have he : z = 0 := by
    by_contra hn
    let u := Units.mk0 z hn
    have hu : IsUnit (u • (1 : A) - T) := by
      rw [IsUnit.smul_sub_iff_sub_inv_smul, Units.smul_def]
      exact h _
    rw [Units.smul_def, ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_resolventSet_iff] at hu
    exact hz hu
  simp [he]
end Algebra

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T F : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H}

/-- The scalar equation for an undetected direction gives explicit invertibility. -/
theorem Quasi.add_of_zero (h : Quasi T) (hz : ∀ z : ℂ, response T φ x z = 0) :
    Quasi (T + φ.smulRight x) := by
  apply Quasi.of_invertible
  intro z
  let R := U T z * (z • φ.smulRight x)
  have he (v : H) : R v = (z * φ v) • U T z x := by
    unfold R
    rw [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, map_smul]
  have hr (v : H) : φ (R v) = 0 := by
    rw [he, map_smul, smul_eq_mul, mul_comm z, mul_assoc]
    exact mul_eq_zero_of_right _ (hz z)
  have hn : IsNilpotent R := by
    refine ⟨2, ?_⟩
    ext v
    rw [pow_two, mul_apply_eq_comp, he (R v), hr, mul_zero, zero_smul]
    rfl
  have hu : 1 - z • (T + φ.smulRight x) = (1 - z • T) * (1 - R) := by
    unfold R
    rw [mul_sub, mul_one, ← mul_assoc, h.U_left, one_mul, smul_add, sub_add_eq_sub_sub]
  rw [hu]
  exact (h.invertible z).mul hn.isUnit_one_sub

theorem lowerRate.omitted_one (h : lowerRate T = 0)
    (hu : Quasi (T + φ.smulRight x)) : ∀ z : ℂ, response T φ x z = 0 := by
  have ht := lowerRate.quasi h
  have hn (z : ℂ) : response T φ x z ≠ 1 := by
    intro he
    obtain ⟨hc, hv⟩ := ht.eigenvalue he
    exact hu.no_nonzero_eigenvalue hc hv
  have hf : {z | response T φ x z = 1}.Finite :=
    Set.finite_empty.subset (fun z hz => (hn z hz).elim)
  obtain ⟨P, hp⟩ := lowerRate.finite_fiber h φ x 1 hf
  have hdeg : (P - 1).degree = 0 := by
    by_contra hh
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P - 1) hh
    exact hn z (by simpa only [Polynomial.IsRoot.def, eval_sub, eval_one,
      sub_eq_zero, ← hp z] using hz)
  have hc (z : ℂ) : (P-1).eval z = (P-1).eval 0 := by
    rw [eq_C_of_degree_eq_zero hdeg, eval_C, eval_C]
  intro z
  have he := hc z
  rw [eval_sub, eval_sub, eval_one, eval_one, ← hp, ← hp, sub_left_inj] at he
  simpa [response] using he

/-- Scalar values for which the perturbation still has spectral radius zero. -/
def stability (T F : H →L[ℂ] H) : Set ℂ :=
  {a : ℂ | spectralRadius ℂ (T + a • F) = 0}

omit [CompleteSpace H] in
theorem scaled_response (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (a z : ℂ) :
    response T (a • φ) x z = a * response T φ x z := by
  simp only [response, entry, smul_apply, smul_eq_mul]
  ring

omit [CompleteSpace H] in
theorem scaled_rank_one (φ : H →L[ℂ] ℂ) (x : H) (a : ℂ) :
    a • φ.smulRight x = (a • φ).smulRight x := by
  ext v
  simp [smul_smul]

theorem lowerRate.stability (h : lowerRate T = 0)
    (hr : Module.rank ℂ (LinearMap.range F.toLinearMap) = 1) :
    MathLab.stability T F = {0} ∨ MathLab.stability T F = Set.univ := by
  obtain ⟨x, φ, _, _, rfl⟩ := rank_one_representation hr
  have ht := lowerRate.quasi h
  by_cases hz : ∀ z, response T φ x z = 0
  · right
    apply Set.eq_univ_of_forall
    intro a
    change spectralRadius ℂ (T + a • φ.smulRight x) = 0
    rw [← Quasi.iff_radius_zero, scaled_rank_one]
    exact ht.add_of_zero fun z => by rw [scaled_response, hz z, mul_zero]
  · left
    ext a
    change spectralRadius ℂ (T + a • φ.smulRight x) = 0 ↔ a = 0
    rw [← Quasi.iff_radius_zero]
    constructor
    · intro hu
      by_contra ha
      rw [scaled_rank_one] at hu
      apply hz
      intro z
      have he := lowerRate.omitted_one h hu z
      rw [scaled_response] at he
      exact (mul_eq_zero.mp he).resolve_left ha
    · intro he
      simpa [he] using ht

#print axioms lowerRate.stability
end MathLab
