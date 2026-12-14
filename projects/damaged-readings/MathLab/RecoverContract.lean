module

public import MathLab.RecoverDual

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W U : Reports K I} {X Y Z : Space K I}
  {r : I → ℤ} {y : K} {m : ℕ}

/-- How many dimensions of X are absent in Y? -/
def missing (X Y : Space K I) := finrank K X - finrank K (X ⊓ Y : Space K I)

def distance (X Y : Space K I) := missing X Y + missing Y X

theorem restore (X Y : Space K I) :
    missing X Y + finrank K (X ⊓ Y : Space K I) = finrank K X :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

theorem missing_mono (X : Space K I) : ∀ ⦃Y Z : Space K I⦄, Y ≤ Z → missing Y X ≤ missing Z X := by
  intro Y Z h
  have hs : finrank K (Y ⊔ X : Space K I) ≤ finrank K (Z ⊔ X : Space K I) :=
    Submodule.finrank_mono (sup_le_sup h (le_refl X))
  have hy := Submodule.finrank_sup_add_finrank_inf_eq Y X
  have hz := Submodule.finrank_sup_add_finrank_inf_eq Z X
  have a := restore Y X
  have b := restore Z X
  omega

theorem missing_anti (X : Space K I) : ∀ ⦃Y Z : Space K I⦄, Y ≤ Z → missing X Z ≤ missing X Y := by
  intro Y Z h
  have hh : finrank K (X ⊓ Y : Space K I) ≤ finrank K (X ⊓ Z : Space K I) :=
    Submodule.finrank_mono (inf_le_inf (le_refl X) h)
  exact Nat.sub_le_sub_left hh _

omit [Fintype I] in
theorem missing_self (X : Space K I) : missing X X = 0 := by
  unfold missing
  rw [inf_idem,Nat.sub_self]

omit [Fintype I] in
theorem missing_le (X Y : Space K I) : missing X Y ≤ finrank K X :=
  Nat.sub_le _ _

/-- An arbitrary distortion of the reports cannot create more total loss
of directions across the windows than was already present in the reports. -/
theorem directed (h : covers r m) (s : Finset K) (y : K) (W U : Reports K I) :
    ∑ j ∈ range (width s m), missing (fiber s W r y (j-m)) (fiber s U r y (j-m)) ≤
    ∑ a ∈ s, missing (W a) (U a) := by
  have hle :
      (∑ j ∈ range (width s m), missing (fiber s W r y (j-m)) (fiber s U r y (j-m))) +
        total s (W ⊓ U) r y m ≤ total s W r y m := by
    unfold total
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hq : fiber s (W ⊓ U) r y (j-m) ≤ fiber s W r y (j-m) ⊓ fiber s U r y (j-m) :=
      le_inf (fiber_reports (fun _ _ => inf_le_left)) (fiber_reports (fun _ _ => inf_le_right))
    exact (Nat.add_le_add_left (Submodule.finrank_mono hq) _).trans_eq (restore _ _)
  have he : (∑ a ∈ s, missing (W a) (U a)) + load s (W ⊓ U) = load s W := by
    unfold load
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => restore (W i) (U i)
  rw [conservation h s y,conservation h s y] at hle
  omega

theorem contract (h : covers r m) (s : Finset K) (y : K) (W U : Reports K I) :
    ∑ j ∈ range (width s m), distance (fiber s W r y (j-m)) (fiber s U r y (j-m)) ≤
    ∑ a ∈ s, distance (W a) (U a) := by
  simp only [distance,sum_add_distrib]
  exact Nat.add_le_add (directed h s y W U) (directed h s y U W)

end MathLab.Recovery


