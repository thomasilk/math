module

public import MathLab.FieldTranslate

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι : Type} {x : ℂ} {z : ι → ℂ}
local notation "F" => Liouvillian

/-- All roots of exp(x) = x + a with elementary a belong to W. -/
theorem root_log (he : exp x - x ∈ F) : x ∈ W := by
  have hs : Closed ({x} : Set ℂ) := by
    refine ⟨Set.finite_singleton x,?_⟩
    rintro a (rfl : a = x)
    apply member_alg
    simpa using (base ({a} : Set ℂ)).add_mem (elementary_le _ he)
      (mem_base (Set.mem_singleton a))
  exact hs.input_W (Set.mem_singleton _)

theorem root_form (he : exp x - x ∈ F) : exp x ∈ E := by
  simpa using E.add_mem (F_E he) (W_E (root_log he))

/-- The shift may depend on the root. Two roots differing by a period
give the same exponential and must be counted only once. -/
theorem roots (hd : Discrepancy) (he : ∀ i, exp (z i) - z i ∈ F)
    (hu : ∀ i, z i ∉ F) (hi : Function.Injective (exp ∘ z)) :
    AlgebraicIndependent F z := by
  apply translates hd z (fun i => ⟨_,he i⟩) (fun i => root_form (he i)) hu _ hi
  intro i
  exact (add_sub_cancel _ _).symm

/-- A fixed elementary shift automatically distinguishes exponential values. -/
theorem fixed_roots (hd : Discrepancy) (a : F) (he : ∀ i, exp (z i) = z i + (a : ℂ))
    (hu : ∀ i, z i ∉ F) (hi : Function.Injective z) : AlgebraicIndependent F z := by
  apply roots hd _ hu
  · intro i j hh
    change exp (z i) = exp (z j) at hh
    rw [he i, he j] at hh
    exact hi (add_right_cancel hh)
  · intro i
    rw [he i,add_sub_cancel_left]
    exact a.property

end MathLab.ClosedTuples

