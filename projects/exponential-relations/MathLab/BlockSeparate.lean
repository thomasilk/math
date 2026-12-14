module

public import MathLab.BlockCollision

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


variable {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)] (p : ∀ i, Form (A i))
  (j : ∀ i, A i)

def different : Prop := ∀ i k, (p i).equivalent (p k) → i = k

def entries (u : Σ i, A i) : ℂ := (p u.1).value (j u.1) u.2

/-- Each extension keeps all unselected inputs outside, even if
the number of summands differs from one equation to the next. -/
theorem separate (hd : Discrepancy) (hi : different p) (S : Finset ι) :
    ∃ (K : IntermediateField ℚ ℂ) (M : Submodule ℚ ℂ), Outer.L ≤ K ∧
      Rigid M K ∧ Full K ∧ (∀ i ∈ S, ∀ a, (p i).value (j i) a ∈ K) ∧
      ∀ i ∉ S, (p i).t ∉ K := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Outer.L,Outer.L.toSubmodule,le_rfl,Outer.L_rigid hd,Outer.tower_full,?_,
      fun i _ => (p i).outside hd⟩
    simp
  | @insert i S hsi ih =>
    obtain ⟨K,M,hl,r,hk,old,new⟩ := ih
    have ht := new i hsi
    refine ⟨(p i).extend K,(p i).enlarge M,hl.trans ((p i).le_extend K),
      (p i).rigid_extend hd r hk ht,(p i).extend_full K,?_,?_⟩
    · intro k h a
      rcases Finset.mem_insert.mp h with h|h
      · subst k
        exact (p i).value_mem K _ _
      exact (p i).le_extend K (old k h a)
    · intro k h h0
      have hq := new k (fun hh => h (Finset.mem_insert_of_mem hh))
      have he := (p i).collision (p k) hd r hk ht hq h0
      exact h (Finset.mem_insert.mpr (Or.inl (hi i k he).symm))

/-- A single selected output can move independently of finitely many
other outputs from the entire collection. -/
theorem move (hd : Discrepancy) (hi : different p) (T : Set (Σ i, A i))
    (ht : T.Finite) (x : T) (v : ℂ) :
    ∃ d : Delta, Outer.L ≤ constants d ∧ d (entries p j x.val) = v ∧
      ∀ y : T, y ≠ x → d (entries p j y.val) = 0 := by
  obtain ⟨⟨i,a⟩,hx⟩ := x
  let S := (ht.image Sigma.fst).toFinset.erase i
  obtain ⟨K,M,hl,r,hk,old,new⟩ := separate p j hd hi S
  have hn := new i (Finset.notMem_erase i _)
  obtain ⟨d,h⟩ := ((p i).readings hd r hk hn (j i)).1 (fun b => if b = a then v else 0)
  refine ⟨d.val,hl.trans d.property,?_,?_⟩
  · simpa [entries] using h a
  rintro ⟨⟨k,b⟩,hy⟩ hne
  by_cases he : k = i
  · subst k
    have hba : b ≠ a := by
      intro e
      subst b
      exact hne rfl
    simpa [entries,hba] using h b
  have hm : k ∈ S := Finset.mem_erase.mpr ⟨he,(ht.image Sigma.fst).mem_toFinset.mpr
    ⟨⟨k,b⟩,hy,rfl⟩⟩
  exact Outer.still_apply d (old k hm b)

end MathLab.Blocks

