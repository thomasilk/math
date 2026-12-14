module

public import MathLab.TwinAnswers

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


variable {p : ℕ → Call} {S T : Set ℕ}

/-- Keep a call precisely when it contributes a new input direction. -/
def select (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) :=
  {i ∈ S | (p i).z ∉ directions M p (prior S i)}

theorem selection_le (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) :
    select M p S ⊆ S := fun _ hi => hi.1

theorem can_recover (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ)
    (T : Set ℕ) (hT : ∀ i ∈ S, i ∈ T → prior S i ⊆ T) :
    directions M p (select M p S ∩ T) = directions M p (S ∩ T) := by
  apply le_antisymm (directions_mono M p (S := select M p S ∩ T) (T := S ∩ T)
    (fun _ h => ⟨h.1.1,h.2⟩))
  apply sup_le (initial M p _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : (p i).z ∈ directions M p (prior S i)
    · have he : directions M p (prior S i) ≤ directions M p (select M p S ∩ T) := by
        apply sup_le (initial M p _)
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact ih j hj.2 ⟨hj.1,hT _ hi.1 hi.2 hj⟩
      exact he h
    · exact direction M p (S := select M p S ∩ T) (i := i) ⟨⟨hi.1,h⟩,hi.2⟩

theorem select_directions (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) :
    directions M p (select M p S) = directions M p S := by
  simpa only [Set.inter_univ] using can_recover M p S Set.univ (fun _ _ _ => Set.subset_univ _)

theorem select_prefix (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) (n : ℕ) :
    directions M p (prior (select M p S) n) = directions M p (prior S n) :=
  can_recover M p S (Set.Iio n) (fun _ _ hi _ hj => Nat.lt_trans hj.2 hi)

theorem Ready.selected (h : Ready M p S) : Ready M p (select M p S) := by
  intro i hi
  unfold ledger
  rw [select_prefix]
  exact h i hi.1

theorem select_fresh (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) :
    Fresh M p (select M p S) := by
  intro i hi
  rw [select_prefix]
  exact hi.2

/-- Keep only the rank-increasing calls. The answers retained are
algebraically independent, and algebraic closure recovers everything. -/
theorem optimal (r : Rigid M K) (hd : Discrepancy) (hk : Full K) (hs : Ready M p S) :
    AlgebraicIndependent K (answers p (select M p S)) ∧
    ledger M p (select M p S) = ledger M p S ∧
    ∀ L, Full L → K ≤ L → (∀ i ∈ select M p S, (p i).answer ∈ L) → ledger M p S ≤ L := by
  have he : ledger M p (select M p S) = ledger M p S := by
    unfold ledger
    rw [select_directions]
  refine ⟨answers_independent r hd hk hs.selected (select_fresh M p S),he,?_⟩
  intro L hl h hl'
  rw [← he]
  exact (hs.selected.minimal r hl).mpr ⟨h,hl'⟩

end MathLab.Towers

