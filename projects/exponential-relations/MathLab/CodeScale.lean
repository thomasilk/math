module

public import MathLab.FieldStack

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open MvPolynomial
variable {K : IntermediateField ℚ ℂ} {ι : Type} {z : ι → ℂ}

/-- Independent affine changes in each coordinate preserve independence. -/
theorem affine_change (hi : AlgebraicIndependent K z) (u v : ι → K) (hu : ∀ i, u i ≠ 0) :
    AlgebraicIndependent K (fun i => (u i : ℂ)*z i + (v i : ℂ)) := by
  let L (i : ι) := C (u i) * MvPolynomial.X i + C (v i)
  let R (i : ι) := C ((u i)⁻¹) * (MvPolynomial.X i - C (v i))
  have he (i : ι) : aeval R (L i) = MvPolynomial.X i := by
    have hh : C (u i) * C ((u i)⁻¹) = (1 : MvPolynomial ι K) := by
      rw [← map_mul,mul_inv_cancel₀ (hu i),map_one]
    unfold L
    rw [map_add,map_mul,aeval_C,aeval_X,aeval_C]
    change C (u i) * (C ((u i)⁻¹) * (MvPolynomial.X i - C (v i))) + C (v i) = _
    rw [← mul_assoc,hh,one_mul,sub_add_cancel]
  have hl : AlgebraicIndependent K L := by
    apply AlgebraicIndependent.of_aeval (x := R)
    simp_rw [he]
    exact MvPolynomial.algebraicIndependent_X _ _
  have hh : (fun i => aeval z (L i)) = (fun i => (u i : ℂ)*z i + (v i : ℂ)) := by
    funext i
    unfold L
    rw [map_add,map_mul,aeval_C,aeval_X,aeval_C]
    rfl
  rw [← hh]
  exact hi.aeval_of_algebraicIndependent hl

theorem affine_iff (u v : ι → K) (hu : ∀ i, u i ≠ 0) :
    AlgebraicIndependent K (fun i => (u i : ℂ)*z i + (v i : ℂ)) ↔ AlgebraicIndependent K z := by
  refine ⟨fun h => ?_,fun hi => affine_change hi u v hu⟩
  have hh := affine_change h (fun i => (u i)⁻¹) (fun i => -((u i)⁻¹ * v i))
    (fun i => inv_ne_zero (hu i))
  have he (i : ι) :
      (((u i)⁻¹ : K) : ℂ) * ((u i : ℂ) * z i + (v i : ℂ)) + ((-((u i)⁻¹ * v i) : K) : ℂ) = z i := by
    have hn : (u i : ℂ) ≠ 0 := fun h => hu i (Subtype.ext h)
    simp only [IntermediateField.coe_neg,IntermediateField.coe_mul,IntermediateField.coe_inv]
    rw [mul_add,inv_mul_cancel_left₀ hn,add_neg_cancel_right]
  simpa only [he] using hh

end MathLab.LogCode

