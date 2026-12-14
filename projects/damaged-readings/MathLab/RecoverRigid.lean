module

public import MathLab.RecoverIncrement

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ} {A B : Motion K I} {y : K}

def Motion.common (A B : Motion K I) : Motion K I where
  vectors := A.vectors ⊓ B.vectors
  cancel p hp f := and_congr (A.cancel p hp f) (B.cancel p hp f)

omit [Fintype I] in
theorem Motion.covers_answer (h : fits s W r d ≤ A.vectors) (y : K) :
    fiber s W r y d ≤ A.plane y := by
  refine sup_le (Submodule.map_mono h) ?_
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨f,A.affix.mp (h (erase_to_shift hf)),rfl⟩

theorem contains_best (h : fits s W r d ≤ A.vectors) :
    (best s W r d).vectors ≤ A.vectors := by
  let B := best s W r d
  let C := A.common B
  have hc : fits s W r d ≤ C.vectors := le_inf h (contains _ _ _ _)
  have le : C.vectors ≤ B.vectors := inf_le_right
  have hh : C.plane 0 = B.plane 0 :=
    le_antisymm (Submodule.map_mono le) ((best_value s W r d 0).le.trans
      (Motion.covers_answer hc 0))
  have hr : C.rank = B.rank := by rw [← C.rank_eq 0,← B.rank_eq 0,hh]
  show B.vectors ≤ A.vectors
  rw [← no_extension le hr]
  exact inf_le_left

theorem best_iff (A : Motion K I) (hk : A.rank = (best s W r d).rank) :
    A.price s W r ≤ (best s W r d).price s W r ↔ fits s W r d ≤ A.vectors := by
  constructor
  · intro he
    have h := A.saving s W r d
    rw [exact_price,← hk] at he
    have hm : A.joint s W r d ≤ fits s W r d := inf_le_left
    have hr := Submodule.finrank_mono hm
    have hh := Submodule.eq_of_le_of_finrank_eq hm (by omega)
    rw [← hh]
    exact inf_le_right
  intro h
  have hm := no_extension (contains_best h) hk.symm
  have ha : best s W r d = A := by
    generalize best s W r d = B at hm ⊢
    cases A
    cases B
    simp_all only
  rw [ha]

/-- The underlying rational model is uniquely optimal. This goes beyond
agreement on K-points, which by itself can be weak over a finite field. -/
theorem unique_motion (A : Motion K I) (hk : A.rank = (best s W r d).rank)
    (he : A.price s W r ≤ (best s W r d).price s W r) : A = best s W r d := by
  have hv := no_extension (contains_best ((best_iff A hk).mp he)) hk.symm
  generalize best s W r d = B at hv ⊢
  cases A
  cases B
  simp_all only

/-- Every optimum at a break contains the lower polynomial solution
system, over any field. -/
theorem best_lower (A : Motion K I) (h : A.price s W r ≤ floorPrice s W r d A.rank) :
    (best s W r (d-1)).vectors ≤ A.vectors := by
  have he := A.saving s W r (d-1)
  rw [sub_add_cancel] at he
  unfold floorPrice at h
  have hm : A.joint s W r (d-1) ≤ fits s W r (d-1) := inf_le_left
  have hr := Submodule.finrank_mono hm
  apply contains_best
  rw [← Submodule.eq_of_le_of_finrank_eq hm (by omega)]
  exact inf_le_right

end MathLab.Recovery

