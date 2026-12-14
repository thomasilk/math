module

public import MathLab.TwinRates

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- Exponentials and algebraic operations, starting over K. -/
def up (K : IntermediateField ℚ ℂ) := iSup (height K)

theorem in_union {B : ℕ → IntermediateField ℚ ℂ} (h : Monotone B) :
    x ∈ iSup B ↔ ∃ n, x ∈ B n := by
  change x ∈ ((iSup B : IntermediateField ℚ ℂ) : Set ℂ) ↔ _
  rw [IntermediateField.coe_iSup_of_directed h.directed_le,Set.mem_iUnion]
  rfl

theorem bounded_height [Finite I] {B : ℕ → IntermediateField ℚ ℂ}
    (h : Monotone B) (hu : ∀ i, u i ∈ iSup B) : ∃ n, ∀ i, u i ∈ B n := by
  choose f hf using fun i => (in_union h).mp (hu i)
  obtain ⟨n,hn⟩ := (Set.finite_range f).bddAbove
  exact ⟨n,fun i => h (hn (Set.mem_range_self i)) (hf i)⟩

theorem mem_up : x ∈ up K ↔ ∃ n, x ∈ height K n :=
  in_union (height_mono K)

theorem le_up (K : IntermediateField ℚ ℂ) : K ≤ up K :=
  le_iSup (height K) 0

theorem up_closed (h : x ∈ up K) : exp x ∈ up K := by
  obtain ⟨n,hn⟩ := mem_up.mp h
  exact mem_up.mpr ⟨n+1,exp_stage (N := (height K n).toSubmodule) hn⟩

theorem up_mono (h : K ≤ L) : up K ≤ up L := by
  apply iSup_mono
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact stage_mono (fun _ hx => ih hx)

/-- Exponentials with inputs anywhere in the upward tower. There is
no limit on the number of heights or the cardinality of the family. -/
theorem pure_exp (r : Rigid M K) (hd : Discrepancy) (h : ∀ i, u i ∈ up K) :
    AlgebraicIndependent K (exp ∘ u) ↔ IndependentMod M u := by
  refine ⟨fun hi => (products_of_independent hi).independent r.outputs, fun hi => ?_⟩
  apply algebraicIndependent_of_finite_type
  intro T ht
  let _ : Finite T := ht
  obtain ⟨n,hn⟩ := bounded_height (height_mono K) (u := u ∘ (Subtype.val : T → I))
    (fun i => h i)
  apply Free.independent
  intro S v
  obtain ⟨g,hg,he⟩ := (hi.comp (Subtype.val : T → I) Subtype.val_injective).assign
    (fun i => v i / exp (u i))
  obtain ⟨d,hk,hu⟩ := upward r hd g.toAddMonoidHom hg n
  refine ⟨d,fun a _ => hk _ a.property,fun i => ?_⟩
  have eq : d (exp (u i)) / exp (u i) = v i / exp (u i) :=
    (hu _ (hn i)).trans (he i)
  exact (div_left_inj' (exp_ne_zero _)).mp eq

end MathLab.Towers

