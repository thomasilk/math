module

public import MathLab.RecoverRealize

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s t : Finset K} {W : Reports K I} {r : I → ℤ} {d e : ℤ} {y : K}

/-- All directions of the answer at y already have degree-d lifts after
omitting the single constraint at y. -/
theorem best_inside (ht : t ⊆ s.erase y) :
    fiber s W r y d ≤ (best s W r d).read t W r y d := by
  refine sup_le ?_ ?_
  · rintro _ ⟨f,hf,rfl⟩
    have hh : f ∈ (best s W r d).joint s W r d := ⟨hf,contains _ _ _ _ hf⟩
    exact ⟨f,(best s W r d).shrink (ht.trans (erase_subset y s)) le_rfl hh,rfl⟩
  · rintro _ ⟨f,hf,rfl⟩
    have hc : shift I y f ∈ (best s W r d).vectors :=
      contains _ _ _ _ (erase_to_shift hf)
    have hh : f ∈ (best s W r d).joint (s.erase y) W r (d-1) :=
      ⟨hf, (best s W r d).affix.mp hc⟩
    exact ⟨f,(best s W r d).shrink ht (by omega) hh,rfl⟩

theorem best_value (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) (y : K) :
    (best s W r d).plane y = fiber s W r y d :=
  le_antisymm (best_upper s W r d y)
    ((best_inside (Subset.refl _)).trans (best s W r d).read_le)

theorem best_full (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) (y : K) :
    (best s W r d).probe r d y = (best s W r d).plane y := by
  apply le_antisymm (best s W r d).probe_le
  rw [best_value,Motion.probe,Motion.read,← Motion.parts,← Motion.blank _ W]
  exact best_inside (empty_subset _)

theorem exact_price (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    (best s W r d).price s W r =
      ((best s W r d).rank:ℤ)*(d+1) - finrank K (fits s W r d) := by
  let A := best s W r d
  have hx : ∀ a ∈ s, A.plane a ≤ A.read (s.erase a) W r a d := by
    intro a _
    rw [show A.plane a = _ from best_value s W r d a]
    exact best_inside (Subset.refl _)
  have hi : A.joint s W r d = fits s W r d := inf_eq_left.mpr (contains s W r d)
  have hs := A.full_charge hx
  rw [hi] at hs
  rw [Motion.price,A.at_height (best_full s W r d 0),Motion.deficit]
  change (A.rank:ℤ) * (d+1) - finrank K (A.parts r d) + A.errors s W = _
  rw [hs,Nat.cast_add]
  change _ = (A.rank:ℤ)*(d+1) - finrank K (fits s W r d)
  omega

theorem optimal (A : Motion K I) (hk : A.rank = (best s W r d).rank) :
    (best s W r d).price s W r ≤ A.price s W r := by
  rw [exact_price,← hk]
  have hm : finrank K (A.joint s W r d) ≤ finrank K (fits s W r d) :=
    Submodule.finrank_mono inf_le_left
  have he := A.saving s W r d
  omega

end MathLab.Recovery

