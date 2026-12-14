module

public import MathLab.WaveBound

/-! Remove the common factor 2i. This puts the positive lengths themselves
in the algebraic independence conclusion. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open MvPolynomial

theorem unscale {ι : Type} {x : ι → ℂ} {c : Liouvillian} (hc : c ≠ 0)
    (h : AlgebraicIndependent Liouvillian (fun i => (c:ℂ)*x i)) :
    AlgebraicIndependent Liouvillian x := by
  let f : ι → MvPolynomial ι Liouvillian := fun i => C c⁻¹ * X i
  let g : ι → MvPolynomial ι Liouvillian := fun i => C c * X i
  have hn : (c:ℂ) ≠ 0 := (map_ne_zero_iff _ (algebraMap Liouvillian ℂ).injective).mpr hc
  have comp : ∀ p : MvPolynomial ι Liouvillian,
      aeval (fun i => (c:ℂ)*x i) (aeval f p) = aeval x p ∧ aeval g (aeval f p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp.1, hp.2, hq.1, hq.2, and_self]
    | mul_X p i hp =>
      simp only [map_mul,hp.1,hp.2,aeval_X]
      have he : aeval (fun i => (c:ℂ)*x i) (C c⁻¹ * X i) = x i := by
        rw [map_mul,aeval_X,aeval_C,map_inv₀]
        exact inv_mul_cancel_left₀ hn _
      have hv : aeval g (C c⁻¹ * X i) = X i := by
        rw [map_mul,aeval_X,aeval_C]
        change C c⁻¹ * (C c * X i) = _
        rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
      change aeval x p * aeval (fun i => (c:ℂ)*x i) (C c⁻¹ * X i) = _ ∧
        p * aeval g (C c⁻¹ * X i) = _
      rw [he,hv]
      exact ⟨rfl,rfl⟩
  apply algebraicIndependent_iff.mpr
  intro p hp
  have he := algebraicIndependent_iff.mp h (aeval f p) ((comp p).1.trans hp)
  exact (comp p).2.symm.trans (by rw [he,map_zero])

theorem lengths (hd : Discrepancy) :
    AlgebraicIndependent Liouvillian (fun i : admissible (2*I) => (i.val:ℂ)) := by
  have hi : I ∈ Liouvillian := by
    apply Liouvillian_complete.1
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [I_sq]
    exact isAlgebraic_one.neg
  have he : 2*I ∈ Liouvillian := Liouvillian.mul_mem (by norm_num) hi
  let c : Liouvillian := ⟨2*I,he⟩
  have hc : c ≠ 0 := by
    intro hz
    exact twoI_ne (congrArg Subtype.val hz)
  exact unscale hc (positive_mix hd twoI_ne)

end MathLab.Waves

