module

public import MathLab.FieldRigid

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


namespace Rigid
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}
  {ι J : Type} {x : ι → ℂ} {z : J → ℂ} (r : Rigid M K)
include r

/-- All fresh logarithms and fresh exponentials move independently, even if
the same number occurs as a log argument and an exponential input. -/
theorem mixed (hd : Discrepancy) (hx : ∀ i, x i ∈ K) (hz : ∀ j, exp (z j) ∈ K)
    (hi : IndependentMod M x) (hj : IndependentMod K.toSubmodule z) :
    AlgebraicIndependent K (Sum.elim (exp ∘ x) z) := by
  apply Free.independent
  intro T v
  obtain ⟨f,hf,he⟩ := hi.assign (fun i => -(v (.inl i) / exp (x i)))
  obtain ⟨g,hg,hl⟩ := hj.assign (fun j => v (.inr j) - f (z j))
  obtain ⟨d,hk,hu,hw⟩ := r.prescribe hd (f+g) (by
    intro a ha
    rw [LinearMap.add_apply,hf _ ha,hg _ (r.inside ha),add_zero])
  refine ⟨d,fun a _ => hk _ a.property,?_⟩
  rintro (i|j)
  · change d (exp (x i)) = v (.inl i)
    rw [hu _ (hx i),LinearMap.add_apply,he,hg _ (hx i),add_zero,neg_neg,
      div_mul_cancel₀ _ (exp_ne_zero _)]
  · change d (z j) = v (.inr j)
    rw [hw _ (hz j),LinearMap.add_apply,hl,add_sub_cancel]

theorem mixed_iff (hd : Discrepancy) (hx : ∀ i, x i ∈ K) (hz : ∀ j, exp (z j) ∈ K) :
    AlgebraicIndependent K (Sum.elim (exp ∘ x) z) ↔
      IndependentMod M x ∧ IndependentMod K.toSubmodule z := by
  refine ⟨fun h => ?_,fun ⟨hi,hj⟩ => r.mixed hd hx hz hi hj⟩
  have he : AlgebraicIndependent K (exp ∘ x) := h.comp Sum.inl Sum.inl_injective
  have hl : AlgebraicIndependent K z := h.comp Sum.inr Sum.inr_injective
  exact ⟨(products_of_independent he).independent r.outputs,affine hl⟩

theorem exponentials (hd : Discrepancy) (hx : ∀ i, x i ∈ K)
    (hi : IndependentMod M x) : AlgebraicIndependent K (exp ∘ x) := by
  apply Free.independent
  intro T v
  obtain ⟨f,hf,he⟩ := hi.assign (fun i => -(v i / exp (x i)))
  obtain ⟨d,hk,hu,_⟩ := r.prescribe hd f hf
  refine ⟨d,fun a _ => hk _ a.property,fun i => ?_⟩
  rw [Function.comp_apply,hu _ (hx i),he,neg_neg,div_mul_cancel₀ _ (exp_ne_zero _)]

theorem logarithms (hd : Discrepancy) (hz : ∀ j, exp (z j) ∈ K)
    (hj : IndependentMod K.toSubmodule z) : AlgebraicIndependent K z := by
  apply Free.independent
  intro T v
  obtain ⟨f,hf,he⟩ := hj.assign v
  obtain ⟨d,hk,_,hu⟩ := r.prescribe hd f (fun a ha => hf a (r.inside ha))
  exact ⟨d,fun a _ => hk _ a.property,fun j => (hu _ (hz j)).trans (he j)⟩

end Rigid

end MathLab.ClosedTuples

