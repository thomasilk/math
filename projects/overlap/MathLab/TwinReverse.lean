module

public import MathLab.TwinLogs

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- The dual correction. Prescribe derivatives of all logarithms with
arguments up through a given log depth. -/
theorem downward (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (g : ℂ →+ ℂ) (hg : ∀ z ∈ K, g z = 0) (n : ℕ) :
    ∃ d : Delta, (∀ z ∈ K, d z = 0) ∧ ∀ z, exp z ∈ depth K n → d z = g z := by
  induction n with
  | zero =>
    obtain ⟨d,hh,h⟩ := choose_delta r hd g (fun z hz => hg z (r.inside hz))
    refine ⟨d,hh,fun z hz => ?_⟩
    have he : d z - d (exp z) / exp z = g z := h z
    rwa [hh _ hz,zero_div,sub_zero] at he
  | succ n ih =>
    obtain ⟨e,he,hu⟩ := ih
    obtain ⟨d,hh,h⟩ := choose_delta r hd (g - rate e) (by
      intro z hz
      change g z - e (exp z) / exp z = 0
      rw [hg _ (r.inside hz),he _ (r.outputs z hz),zero_div,sub_zero])
    have ha := agree (depth_rigid r n) d e (fun z hz => by
      rw [h,hu _ (output_of (depth_full hk n) hz)]
      rfl)
    refine ⟨d,hh,fun z hz => ?_⟩
    have h' : d z - d (exp z) / exp z = g z - e (exp z) / exp z := h z
    rwa [ha _ hz,sub_left_inj] at h'

/-- All logarithms with arguments in the downward tower. -/
theorem pure_log (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (h : ∀ i, exp (u i) ∈ down K) :
    AlgebraicIndependent K u ↔ IndependentMod K.toSubmodule u := by
  refine ⟨affine,fun hi => ?_⟩
  apply algebraicIndependent_of_finite_type
  intro T ht
  let _ : Finite T := ht
  obtain ⟨n,hn⟩ := bounded_height (depth_mono K) (u := fun i : T => exp (u i))
    (fun i => h i)
  apply Free.independent
  intro S v
  obtain ⟨g,hg,he⟩ := (hi.comp (Subtype.val : T → I) Subtype.val_injective).assign v
  obtain ⟨d,hs,hu⟩ := downward r hd hk g.toAddMonoidHom hg n
  exact ⟨d,fun a _ => hs _ a.property,fun i => (hu _ (hn i)).trans (he i)⟩

end MathLab.Towers

