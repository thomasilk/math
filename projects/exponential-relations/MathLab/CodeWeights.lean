module

public import MathLab.FieldHeights

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open MvPolynomial
variable {K : IntermediateField ℚ ℂ} {ι J : Type} {z : ι → ℂ} {w : J → ℂ}

/-- For each fresh variable, all independent scalar multiples are
independent over the rationals modulo the coefficient field. -/
theorem weighted (hi : AlgebraicIndependent K z) (hw : ∀ j, w j ∈ K)
    (hl : LinearIndependent ℚ w) :
    IndependentMod K.toSubmodule (fun i : ι × J => w i.2 * z i.1) := by
  classical
  rw [independentMod_iff]
  intro T a ha j hj
  let c : K := ⟨_,ha⟩
  let l (k : J) : K := ⟨_,hw k⟩
  let m (i : ι) := Finsupp.single i (1 : ℕ)
  let p := ∑ i ∈ T, a i • monomial (m i.1) (l i.2)
  have he : aeval z p = aeval z (C c) := by
    unfold p m
    simp only [map_sum,map_zsmul,aeval_monomial,Finsupp.prod_single_index,
      pow_zero,pow_one,aeval_C]
    rfl
  have hc : p.coeff (m j.1) = 0 := by
    rw [hi he,coeff_C_of_ne_zero (show m j.1 ≠ 0 by simp [m])]
  obtain ⟨f,hf⟩ := ClosedTuples.assign hl (fun k => if k = j.2 then 1 else 0)
  let g : K →+ ℂ := f.toAddMonoidHom.comp (algebraMap K ℂ).toAddMonoidHom
  have hg (k : J) : g (l k) = if k = j.2 then 1 else 0 := hf k
  have hh := congrArg g hc
  unfold p at hh
  rw [coeff_sum,map_sum,map_zero,Finset.sum_eq_single_of_mem j hj] at hh
  · rw [coeff_smul,coeff_monomial,ite_eq_left rfl,map_zsmul,hg,ite_eq_left rfl] at hh
    simpa using hh
  · intro i _ hne
    rw [coeff_smul,coeff_monomial,map_zsmul]
    by_cases h : m i.1 = m j.1
    · have h1 : i.1 = j.1 := by
        by_contra hn
        have h' := DFunLike.congr_fun h i.1
        simp [m,hn] at h'
      have h2 : i.2 ≠ j.2 := fun h' => hne (Prod.ext h1 h')
      rw [ite_eq_left h,hg,ite_eq_right h2,smul_zero]
    · rw [ite_eq_right h,map_zero,smul_zero]

end MathLab.LogCode

