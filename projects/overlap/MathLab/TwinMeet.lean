module

public import MathLab.TwinSplit

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- A discrepancy vanishing on the overlap can be prescribed on M while
leaving N fixed. -/
theorem split_at (r : Rigid M K) (s : Rigid N L) (hd : Discrepancy)
    (d : Delta) (hd0 : ∀ z ∈ M ⊓ N, d z - rate d z = 0) :
    ∃ e : Delta, (∀ a ∈ K, e a = d a) ∧ ∀ a ∈ L, e a = 0 := by
  let f := d.toLinearMap - (rate d).toRatLinearMap
  obtain ⟨g,hg,hh⟩ := separate (M := M) (N := N) f (fun z hm hn => hd0 z ⟨hm,hn⟩)
  obtain ⟨e,he⟩ := hd g.toAddMonoidHom
  exact ⟨e,agree r e d (fun z hz => (he z).trans (hg z hz)),
    s.kill e (fun z hz => (he z).trans (hh z hz))⟩

/-- Every common element is forced by the common inputs. -/
theorem meet (r : Rigid M K) (s : Rigid N L) (hd : Discrepancy) :
    Rigid (M ⊓ N) (K ⊓ L) := by
  refine ⟨fun _ h => ⟨r.inside h.1,s.inside h.2⟩,
    fun z h => ⟨r.outputs z h.1,s.outputs z h.2⟩,?_⟩
  intro d h x hx
  obtain ⟨e,he,h0⟩ := split_at r s hd d h
  exact (he x hx.1).symm.trans (h0 x hx.2)

/-- Compatible derivations can be imposed simultaneously on both fields. -/
theorem glue (r : Rigid M K) (s : Rigid N L) (hd : Discrepancy)
    (d e : Delta) (h : ∀ a ∈ K ⊓ L, d a = e a) :
    ∃ g : Delta, (∀ a ∈ K, g a = d a) ∧ ∀ a ∈ L, g a = e a := by
  obtain ⟨f,hf,h0⟩ := split_at r s hd (d-e) (by
    intro z hz
    change d z - e z - (d (exp z) - e (exp z)) / exp z = 0
    rw [h z ((meet r s hd).inside hz),h _ ((meet r s hd).outputs z hz),
      sub_self,sub_self,zero_div,sub_zero])
  refine ⟨f+e,fun a ha => ?_,fun a ha => ?_⟩
  · change f a + e a = d a
    rw [hf _ ha]
    exact sub_add_cancel _ _
  · change f a + e a = e a
    rw [h0 _ ha,zero_add]

theorem full_inf (hk : Full K) (hl : Full L) : Full (K ⊓ L) :=
  fun a ha => ⟨hk a (extend_alg inf_le_left ha),hl a (extend_alg inf_le_right ha)⟩

end MathLab.Towers

