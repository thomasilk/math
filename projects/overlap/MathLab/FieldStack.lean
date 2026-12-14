module

public import MathLab.FieldStages

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {K L : IntermediateField ℚ ℂ} {ι J : Type} {z : ι → ℂ} {y : J → ℂ}

/-- Stack two independent layers. -/
theorem stack (h : K ≤ L) (hz : ∀ i, z i ∈ L) (hi : AlgebraicIndependent K z)
    (hy : AlgebraicIndependent L y) : AlgebraicIndependent K (Sum.elim y z) := by
  let _ : Algebra K L := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply hi.sumElim_of_tower _ hy
  rintro a ⟨i,rfl⟩
  exact ⟨⟨_,hz i⟩,rfl⟩

/-- An independent family may be indexed by any injection covered by a
larger independent family. -/
theorem cover_independent (f : J → ι) (T : Set ι)
    (h : ∀ i ∈ T, ∃ j, f j = i) (hi : AlgebraicIndependent K (z ∘ f)) :
    AlgebraicIndependent K (fun i : T => z i) := by
  choose g hg using fun i : T => h i i.property
  have hgi : Function.Injective g := by
    intro i j e
    exact Subtype.ext ((hg i).symm.trans ((congrArg f e).trans (hg j)))
  have he : (z ∘ f) ∘ g = (fun i : T => z i) := funext (fun i => congrArg z (hg i))
  rw [← he]
  exact hi.comp g hgi

variable {I : ℕ → Type} {B : ℕ → IntermediateField ℚ ℂ} {w : (Σ n, I n) → ℂ}

theorem stack_prefix (hb : Monotone B) (hw : ∀ n i, w ⟨n,i⟩ ∈ B (n+1))
    (hi : ∀ n, AlgebraicIndependent (B n) (fun i => w ⟨n,i⟩)) (n : ℕ) :
    AlgebraicIndependent (B 0) (fun i : {i : Σ n, I n // i.1 < n} => w i) := by
  induction n with
  | zero =>
    have : IsEmpty {i : Σ n, I n // i.1 < 0} := ⟨fun i => Nat.not_lt_zero _ i.property⟩
    exact algebraicIndependent_empty_type
  | succ n ih =>
    let T := {i : Σ n, I n // i.1 < n}
    let f : I n ⊕ T → Σ n, I n := Sum.elim (Sigma.mk n) Subtype.val
    have hu : ∀ i : T, w i ∈ B n := fun i =>
      hb (Nat.succ_le_of_lt i.property) (hw i.val.1 i.val.2)
    have hh := stack (hb (Nat.zero_le n)) hu ih (hi n)
    apply cover_independent f {i | i.1 < n+1} _ (z := w)
    · have he : w ∘ f = Sum.elim (fun i => w ⟨n,i⟩) (fun i : T => w i) := by
        funext i
        cases i <;> rfl
      rwa [he]
    · rintro ⟨m,i⟩ (hm : m < n+1)
      rcases (Nat.le_of_lt_succ hm).eq_or_lt with h|h
      · subst m
        exact ⟨.inl i,rfl⟩
      · exact ⟨.inr ⟨⟨m,i⟩,h⟩,rfl⟩

/-- The union of independent successively higher layers is independent
over the initial field, with no bound on the number of layers. -/
theorem stack_all (hb : Monotone B) (hw : ∀ n i, w ⟨n,i⟩ ∈ B (n+1))
    (hi : ∀ n, AlgebraicIndependent (B n) (fun i => w ⟨n,i⟩)) :
    AlgebraicIndependent (B 0) w := by
  apply algebraicIndependent_of_finite_type
  intro T ht
  obtain ⟨n,hn⟩ := (ht.image Sigma.fst).bddAbove
  let g (i : T) : {i : Σ n, I n // i.1 < n+1} :=
    ⟨i, Nat.lt_succ_of_le (hn (Set.mem_image_of_mem _ i.property))⟩
  exact (stack_prefix hb hw hi (n+1)).comp g (fun i j he =>
    Subtype.ext (congrArg (fun t : {i : Σ n, I n // i.1 < n+1} => t.val) he))

end MathLab.ClosedTuples

