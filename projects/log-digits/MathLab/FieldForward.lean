module

public import MathLab.FieldTraces
public import MathLab.FieldLogs
public import MathLab.FieldPartial

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


/-- Rational independence after passing to the additive quotient by M. -/
def IndependentMod {ι : Type} (M : Submodule ℚ ℂ) (z : ι → ℂ) : Prop :=
  LinearIndependent ℚ (M.mkQ ∘ z)

variable {ι J : Type} {z : ι → ℂ} {M : Submodule ℚ ℂ}

theorem IndependentMod.comp (h : IndependentMod M z) (u : J → ι) (hu : Function.Injective u) :
    IndependentMod M (z ∘ u) :=
  LinearIndependent.comp h u hu

theorem IndependentMod.assign (h : IndependentMod M z) (v : ι → ℂ) :
    ∃ f : ℂ →ₗ[ℚ] ℂ, (∀ a ∈ M, f a = 0) ∧ ∀ i, f (z i) = v i := by
  obtain ⟨g,hg⟩ := ClosedTuples.assign (z := M.mkQ ∘ z) h v
  refine ⟨g.comp M.mkQ, fun a ha => ?_, hg⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr ha, map_zero]

variable (hd : Discrepancy)
include hd

/-- All additive assignments on a finite set of logarithms, subject to fixing
the elementary field, are genuine derivative assignments. -/
theorem logarithm_free [Finite ι] (hz : ∀ i, z i ∈ W)
    (hi : IndependentMod Liouvillian.toSubmodule z) : Free Liouvillian z := by
  obtain ⟨s,hs,h⟩ := join_logs z hz
  intro T v
  obtain ⟨f,hf,hv⟩ := hi.assign v
  obtain ⟨d,hz'⟩ := hs.match_values hd f hf
  exact ⟨d.val, fun a _ => fixed_apply d a.property, fun i => (hz' _ (h i)).trans (hv i)⟩

/-- Exponentials can move independently while we fix any finite set of
coefficients in A. The arguments must be rationally independent modulo W. -/
theorem exponential_free [Finite ι] (hz : ∀ i, z i ∈ A) (hi : IndependentMod W z) :
    Free A (exp ∘ z) := by
  intro T v
  obtain ⟨s,hs,hh⟩ := collect T (fun a : A => (a : ℂ)) (fun a => a.property)
  obtain ⟨t,ht,hu⟩ := collect_all z hz
  obtain ⟨f,hf,hv⟩ := hi.assign (fun i => -(v i / exp (z i)))
  obtain ⟨d,hd'⟩ := relative hd f (fun a ha => hf a (elementary_W ha))
  have hk := (hs.union ht).lock hd d (fun a ha =>
    (hd' a).trans (hf a ((hs.union ht).input_W ha)))
  refine ⟨d.val, fun a ha => through_base d hk
    (extend_alg (base_mono Set.subset_union_left) (hh a ha)), fun i => ?_⟩
  have he := (hd' (z i)).trans (hv i)
  have he' : d.val (z i) = 0 :=
    through_base d hk (extend_alg (base_mono Set.subset_union_right) (hu i))
  rw [he', zero_sub, neg_inj] at he
  exact (div_left_inj' (exp_ne_zero _)).mp he

theorem logarithm_independent (hz : ∀ i, z i ∈ W)
    (hi : IndependentMod Liouvillian.toSubmodule z) :
    AlgebraicIndependent Liouvillian z := by
  apply algebraicIndependent_of_finite_type
  intro T ht
  let _ : Finite T := ht
  exact (logarithm_free hd (fun i : T => hz i) (hi.comp Subtype.val Subtype.val_injective)).independent

theorem exponential_independent (hz : ∀ i, z i ∈ A) (hi : IndependentMod W z) :
    AlgebraicIndependent A (exp ∘ z) := by
  apply algebraicIndependent_of_finite_type
  intro T ht
  let _ : Finite T := ht
  exact (exponential_free hd (fun i : T => hz i) (hi.comp Subtype.val Subtype.val_injective)).independent

end MathLab.ClosedTuples

