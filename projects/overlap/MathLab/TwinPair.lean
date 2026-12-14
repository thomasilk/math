module

public import MathLab.TwinSelect
public import MathLab.TwinAmalgam

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


variable {p q : ℕ → Call} {S T : Set ℕ}

theorem base_in (r : Rigid M K) (p : ℕ → Call) (S : Set ℕ) :
    K ≤ ledger M p S :=
  (field_le r).trans (stage_mono (initial M p S))

theorem recorded_full (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) :
    Full (ledger M p S) := fun _ h => stage_closed h

/-- Every field element shared between two recipes is algebraic over
the common inputs and their exponentials. The recipes may differ in
length and choose completely different branches. -/
theorem overlap (r : Rigid M K) (hd : Discrepancy)
    (hp : Ready M p S) (hq : Ready M q T) :
    ledger M p S ⊓ ledger M q T = stage (directions M p S ⊓ directions M q T) :=
  common (hp.rigid r) (hq.rigid r) hd (recorded_full M p S) (recorded_full M q T)

theorem compare (r : Rigid M K) (hd : Discrepancy)
    (hp : Ready M p S) (hq : Ready M q T) :
    ledger M p S ≤ ledger M q T ↔ directions M p S ≤ directions M q T :=
  order_test (hp.rigid r) (hq.rigid r) hd (recorded_full M q T)

/-- A single intersection of rational vector spaces detects disjointness
of fields, even when one or both lists have internal redundancies. -/
theorem disjoint_recipes (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (hp : Ready M p S) (hq : Ready M q T) :
    (IntermediateField.extendScalars (base_in r p S)).LinearDisjoint
      (IntermediateField.extendScalars (base_in r q T)) ↔
    directions M p S ⊓ directions M q T = M := by
  rw [disjoint_iff (hp.rigid r) (hq.rigid r) r hd hk]
  exact ⟨fun h => le_antisymm h (le_inf (initial M p S) (initial M q T)), fun h => h.le⟩

theorem over_common (r : Rigid M K) (hd : Discrepancy)
    (hp : Ready M p S) (hq : Ready M q T) :
    (IntermediateField.extendScalars
      (inf_le_left : ledger M p S ⊓ ledger M q T ≤ ledger M p S)).LinearDisjoint
      (IntermediateField.extendScalars
        (inf_le_right : ledger M p S ⊓ ledger M q T ≤ ledger M q T)) :=
  over_intersection (hp.rigid r) (hq.rigid r) hd (recorded_full M p S) (recorded_full M q T)

end MathLab.Towers

