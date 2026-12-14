module

public import MathLab.TwinRelation
public import MathLab.TwinMeet
public import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


open IntermediateField

variable {B : IntermediateField ℚ ℂ} {P : Submodule ℚ ℂ}

/-- An input accounts for both itself and its exponential. If all
common inputs and their outputs are in B, then any linear independence
over B in K survives allowing coefficients from L. -/
theorem preserve (r : Rigid M K) (s : Rigid N L) (hd : Discrepancy) (hb : Full B)
    (hl : B ≤ L) (common : ∀ a ∈ M ⊓ N, a ∈ B ∧ exp a ∈ B)
    (h : ∀ i, u i ∈ K) (hi : LinearIndependent B u) :
    LinearIndependent L u := by
  refine keep_by (K := K) ?_ h hi
  intro x hx hn
  obtain ⟨d,h0,h1,h2⟩ := move_in hl hb hx hn
  obtain ⟨e,he,hh⟩ := split_at s r hd d (by
    intro a ha
    obtain ⟨ha',he'⟩ := common a ⟨ha.2,ha.1⟩
    change d a - d (exp a) / exp a = 0
    rw [h0 _ ha',h0 _ he',zero_div,sub_zero])
  exact ⟨e,hh,fun a ha => by rw [he _ ha]; exact h1 a ha,(he _ hx).trans h2⟩

/-- No algebraic closure assumption on the two larger fields is needed. -/
theorem amalgam (r : Rigid M K) (s : Rigid N L) (hd : Discrepancy)
    (hb : Full B) (hk : B ≤ K) (hl : B ≤ L)
    (common : ∀ a ∈ M ⊓ N, a ∈ B ∧ exp a ∈ B) :
    (extendScalars hk).LinearDisjoint (extendScalars hl) := by
  let b := Basis.ofVectorSpace B (extendScalars hk)
  apply LinearDisjoint.of_basis_left b
  exact preserve r s hd hb hl common (u := (extendScalars hk).val ∘ b)
    (fun i => (b i).property)
    (b.linearIndependent.map' (extendScalars hk).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr (extendScalars hk).val.injective))

/-- At the full intersection the compatibility is automatic. -/
theorem over_intersection (r : Rigid M K) (s : Rigid N L) (hd : Discrepancy)
    (hk : Full K) (hl : Full L) :
    (extendScalars (inf_le_left : K ⊓ L ≤ K)).LinearDisjoint
      (extendScalars (inf_le_right : K ⊓ L ≤ L)) :=
  amalgam r s hd (full_inf hk hl) inf_le_left inf_le_right
    (fun a ha => ⟨(meet r s hd).inside ha,(meet r s hd).outputs a ha⟩)

theorem base_of_shared {F C : Type} [Field F] [Field C] [Algebra F C]
    {A B : IntermediateField F C} (h : A.LinearDisjoint B)
    {a : C} (ha : a ∈ A) (hb : a ∈ B) : ∃ b : F, algebraMap F C b = a := by
  have h' : a ∈ A ⊓ B := ⟨ha,hb⟩
  rw [h.inf_eq_bot,mem_bot] at h'
  exact h'

theorem common_le {F C : Type} [Field F] [Field C] [Algebra F C]
    {K A B : IntermediateField F C} (ha : K ≤ A) (hb : K ≤ B)
    (h : (extendScalars ha).LinearDisjoint (extendScalars hb)) : A ⊓ B ≤ K := by
  intro x hx
  obtain ⟨t,ht⟩ := base_of_shared h (a := x) hx.1 hx.2
  exact ht ▸ t.property


/-- Linear disjointness is equivalent to a test on input spaces. -/
theorem disjoint_iff (r : Rigid M K) (s : Rigid N L) (t : Rigid P B) (hd : Discrepancy)
    (hb : Full B) (hk : B ≤ K) (hl : B ≤ L) :
    (extendScalars hk).LinearDisjoint (extendScalars hl) ↔ M ⊓ N ≤ P := by
  refine ⟨fun h a ha => ?_,fun h => amalgam r s hd hb hk hl
    (fun a ha => ⟨t.inside (h ha),t.outputs _ (h ha)⟩)⟩
  have he := common_le hk hl h
  exact (t.domain hd _).mpr
    ⟨he ((meet r s hd).inside ha),he ((meet r s hd).outputs _ ha)⟩

end MathLab.Towers

