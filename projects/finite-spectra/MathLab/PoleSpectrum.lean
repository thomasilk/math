import MathLab.PoleBase

/-! Away from zero the whole spectrum is the point spectrum. A one-dimensional inverse formula also excludes residual and continuous spectrum. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable [CompleteSpace H]

theorem invert (h : Quasi T) {z : ℂ} (hn : det T φ x z ≠ 0) :
    IsUnit (1 - z • add T φ x) := by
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
  have hu : 1 - z • add T φ x = (1 - z • T) * (1 - R) := by
    unfold R add
    rw [mul_sub, mul_one, ← mul_assoc, h.U_left, one_mul, smul_add, sub_add_eq_sub_sub]
  rw [hu]
  exact (h.invertible z).mul (one_sub_update hr (Ne.symm (sub_ne_zero.mp hn)))

theorem spectrum_iff (h : Quasi T) {b : ℂ} (hb : b ≠ 0) :
    b ∈ spectrum ℂ (add T φ x) ↔ b ∈ eig (add T φ x) := by
  constructor
  · intro hm
    rw [eigen_iff h]
    by_contra hn
    let u := Units.mk0 b hb
    have hu : IsUnit (u • (1 : H →L[ℂ] H) - add T φ x) := by
      rw [IsUnit.smul_sub_iff_sub_inv_smul, Units.smul_def]
      exact invert h hn
    rw [Units.smul_def, ← Algebra.algebraMap_eq_smul_one] at hu
    exact spectrum.mem_iff.mp hm hu
  rintro ⟨_,he⟩
  obtain ⟨v,hv,hn⟩ := he.exists_hasEigenvector
  have heq : add T φ x v = b • v := Module.End.mem_eigenspace_iff.mp hv
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one]
  intro hu
  apply hn
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  rw [map_zero,sub_apply,heq,smul_apply,one_apply_eq_self,sub_self]

theorem finite_spectrum (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) :
    (spectrum ℂ (add T φ x)).Finite ↔ (eig (add T φ x)).Finite := by
  constructor
  · intro hs
    exact hs.subset (fun _ hm => (spectrum_iff h hm.1).mpr hm)
  intro he
  apply (he.insert 0).subset
  intro b hb
  exact mem_insert_iff.mpr (or_iff_not_imp_left.mpr (fun hn => (spectrum_iff h hn).mp hb))

end MathLab.Pole
