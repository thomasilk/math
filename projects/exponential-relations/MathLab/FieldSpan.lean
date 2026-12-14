module

public import MathLab.FieldForms

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι J : Type} {x : J → ℂ} {u : ι → ℂ} {a : ℂ}
local notation "F" => Liouvillian

/-- All finite F-linear combinations of logarithms of numbers in A. -/
def E : Submodule F ℂ := Submodule.span F (W : Set ℂ)

theorem W_E (ha : a ∈ W) : a ∈ E := Submodule.subset_span ha

theorem F_E (ha : a ∈ F) : a ∈ E := W_E (elementary_W ha)

theorem E_A (ha : a ∈ E) : a ∈ A := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact W_mem_A hx
  | zero => exact A.zero_mem
  | add x y _ _ hx hy => exact A.add_mem hx hy
  | smul b x _ hx => exact A.mul_mem (elementary_A b.property) hx

/-- The F-affine span of the given entries. -/
def flatSpan (x : J → ℂ) : Submodule F ℂ :=
  Submodule.span F ((F : Set ℂ) ∪ Set.range x)

theorem flat_of_Q
    (ha : Liouvillian.toSubmodule.mkQ a ∈ Submodule.span ℚ (Set.range (Liouvillian.toSubmodule.mkQ ∘ x))) :
    a ∈ flatSpan x := by
  let V := (flatSpan x).restrictScalars ℚ
  have hc : Liouvillian.toSubmodule ≤ V := fun _ h => Submodule.subset_span (Or.inl h)
  have hs : Submodule.span ℚ (Set.range (Liouvillian.toSubmodule.mkQ ∘ x)) ≤ V.map Liouvillian.toSubmodule.mkQ := by
    apply Submodule.span_le.mpr
    rintro b ⟨j,rfl⟩
    exact ⟨x j,Submodule.subset_span (Or.inr (Set.mem_range_self _)),rfl⟩
  obtain ⟨b,hb,hh⟩ := hs ha
  have hab : a-b ∈ Liouvillian.toSubmodule := (Submodule.Quotient.eq Liouvillian.toSubmodule).mp hh.symm
  have h : a ∈ V := by simpa using V.add_mem (hc hab) hb
  exact h

theorem flat_as_form [Fintype J] (ha : a ∈ flatSpan x) :
    ∃ k c, a = linearForm x k c := by
  classical
  induction ha using Submodule.span_induction with
  | mem a h =>
    rcases h with h|⟨j,rfl⟩
    · exact ⟨⟨a,h⟩,0,by simp [linearForm]⟩
    · refine ⟨0,fun i => if i = j then 1 else 0,?_⟩
      rw [linearForm,Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
  | zero => exact ⟨0,0,by simp [linearForm]⟩
  | add a b _ _ ha hb =>
    obtain ⟨k,c,rfl⟩ := ha
    obtain ⟨l,d,rfl⟩ := hb
    refine ⟨k+l,c+d,?_⟩
    simp only [linearForm,Pi.add_apply,IntermediateField.coe_add,add_mul,Finset.sum_add_distrib]
    ring
  | smul a b _ hb =>
    obtain ⟨k,c,rfl⟩ := hb
    refine ⟨a*k,fun j => a*c j,?_⟩
    change (a : ℂ) * linearForm x k c = _
    simp only [linearForm,IntermediateField.coe_mul,mul_add,Finset.mul_sum,mul_assoc]

end MathLab.ClosedTuples

