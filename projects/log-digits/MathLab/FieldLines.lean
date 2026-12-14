module

public import MathLab.FieldBasis

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι J : Type} {z : ι → ℂ}
local notation "F" => Liouvillian

/-- Distinct lines in the F-linear span, other than the constant line, give
independent logarithms for any choices of their representatives and branches. -/
theorem lines (hd : Discrepancy) (hz : ∀ i, exp (z i) ∈ E)
    (hn : ∀ i, exp (z i) ∉ F)
    (hs : ∀ i j, i ≠ j → exp (z i) / exp (z j) ∉ F) :
    AlgebraicIndependent F z := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T ht
  let _ : Finite T := ht
  obtain ⟨J,fJ,x,hx,hi,hf⟩ := basis_cover hd (fun i : T => hz i)
  let _ := Fintype.ofFinite J
  choose k c hc using fun i => flat_as_form (hf i)
  apply projective hd (z := fun i : T => z i) (fun i => E_A (hz i)) (fun i j h => hs i j (fun e => h (Subtype.ext e)))
  intro i
  have hh : ∃ j, c i j ≠ 0 := by
    by_contra! h
    apply hn i
    rw [hc i]
    simp [linearForm,h]
  obtain ⟨j,hj⟩ := hh
  obtain ⟨d,h⟩ := partial_at hd hx hi j
  have h' (l : T) : d.val (exp (z l)) = c l j := by
    rw [hc l,linearForm_derivative d h]
  refine ⟨d,fun l => h' l ▸ (c l j).property,?_⟩
  rw [h' i]
  exact fun hh => hj (Subtype.ext hh)

/-- The only obstructions are a constant argument or a pair with constant ratio. -/
theorem lines_iff (hd : Discrepancy) (hz : ∀ i, exp (z i) ∈ E) :
    AlgebraicIndependent F z ↔
      (∀ i, exp (z i) ∉ F) ∧ (∀ i j, i ≠ j → exp (z i) / exp (z j) ∉ F) := by
  refine ⟨fun h => ?_,fun h => lines hd hz h.1 h.2⟩
  have hi : LinearIndependent ℚ (Liouvillian.toSubmodule.mkQ ∘ z) := affine h
  constructor
  · intro i he
    exact hi.ne_zero i ((Submodule.Quotient.mk_eq_zero Liouvillian.toSubmodule).mpr
      ((Liouvillian_complete.2 _).mpr he))
  · intro i j hij he
    rw [← exp_sub] at he
    exact hij (hi.injective ((Submodule.Quotient.eq Liouvillian.toSubmodule).mpr
      ((Liouvillian_complete.2 _).mpr he)))

/-- In particular, pairwise testing suffices on this set of logarithms. -/
theorem independent_differences (hd : Discrepancy) (hz : ∀ i, exp (z i) ∈ E)
    (hn : ∀ i, z i ∉ F)
    (hs : ∀ i j, i ≠ j → z i - z j ∉ F) :
    AlgebraicIndependent F z := by
  apply lines hd hz (fun i h => hn i ((Liouvillian_complete.2 _).mpr h))
  intro i j hij h
  rw [← exp_sub] at h
  exact hs i j hij ((Liouvillian_complete.2 _).mpr h)

end MathLab.ClosedTuples

