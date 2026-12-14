module

public import MathLab.TwinData
public import MathLab.TwinJoin

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


namespace Call

theorem both (c : Call) : c.given ∈ K ∧ c.answer ∈ K ↔ c.z ∈ K ∧ exp c.z ∈ K := by
  unfold given answer
  split <;> simp only [and_comm]

theorem pass (c : Call) (d : Delta) (h : d c.z - rate d c.z = 0) (hg : d c.given = 0) :
    d c.answer = 0 := by
  have hh : d c.z = d (exp c.z) / exp c.z := sub_eq_zero.mp h
  unfold given at hg
  unfold answer
  split
  · rename_i hf
    rw [ite_eq_left hf] at hg
    exact (div_eq_zero_iff.mp (hh.symm.trans hg)).resolve_right (exp_ne_zero _)
  · rename_i hf
    rw [ite_eq_right hf] at hg
    rwa [hg,zero_div] at hh

end Call

variable {p : ℕ → Call} {S T : Set ℕ}

/-- Inputs recorded by any specified collection of calls. -/
def directions (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) : Submodule ℚ ℂ :=
  M ⊔ Submodule.span ℚ ((fun i => (p i).z) '' S)

/-- Earlier calls. Gaps in a schedule are permitted. -/
def prior (S : Set ℕ) (n : ℕ) := S ∩ Set.Iio n

def ledger (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) := stage (directions M p S)

/-- Each known side is obtained by algebraic operations from the base
and the inputs and outputs already recorded. -/
def Ready (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) : Prop :=
  ∀ i ∈ S, (p i).given ∈ ledger M p (prior S i)

theorem direction (M : Submodule ℚ ℂ) (p : ℕ → Call) {i : ℕ} (hi : i ∈ S) :
    (p i).z ∈ directions M p S :=
  (le_sup_right : Submodule.span ℚ ((fun i => (p i).z) '' S) ≤ directions M p S)
    (Submodule.subset_span (Set.mem_image_of_mem _ hi))

theorem initial (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) :
    M ≤ directions M p S := le_sup_left

theorem directions_mono (M : Submodule ℚ ℂ) (p : ℕ → Call) (h : S ⊆ T) :
    directions M p S ≤ directions M p T :=
  sup_le_sup_left (Submodule.span_mono (Set.image_mono h)) M

theorem ledger_mono (M : Submodule ℚ ℂ) (p : ℕ → Call) (h : S ⊆ T) :
    ledger M p S ≤ ledger M p T :=
  stage_mono (directions_mono M p h)

theorem Ready.prefix (h : Ready M p S) (n : ℕ) : Ready M p (prior S n) := by
  intro i hi
  exact ledger_mono M p (S := prior S i) (T := prior (prior S n) i)
    (fun _ hj => ⟨⟨hj.1,Nat.lt_trans hj.2 hi.2⟩,hj.2⟩) (h i hi.1)

theorem available (M : Submodule ℚ ℂ) (p : ℕ → Call) {i : ℕ} (hi : i ∈ S) :
    (p i).answer ∈ ledger M p S :=
  ((p i).both.mpr ⟨inside_stage (direction M p hi),exp_stage (direction M p hi)⟩).2

end MathLab.Towers

