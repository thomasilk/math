module

public import MathLab.RecoverForced

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {m : ℕ}
    {P Q : Space K I} {y : K} {d e : ℤ}

/-- Keep only individually realizable directions lying in the prescribed
plane, then take the span. Intersection and taking the span need not commute. -/
def inside (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (P : Space K I) (d : ℤ) :=
  (P ⊓ window s W r y d) ⊔ (P ⊓ window (s.erase y) W r y (d-1))

omit [Fintype I] in
theorem generators :
    inside s W r y P d =
      Submodule.span K ((P : Set (I → K)) ∩ offered s W r y d) := by
  symm
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨hx,ha⟩
    rcases (alternatives _ _ _ _ _ _).mp ha with he|he
    · exact Submodule.mem_sup_left ⟨hx,he⟩
    exact Submodule.mem_sup_right ⟨hx,he⟩
  · apply sup_le
    · rintro x ⟨hx,ha⟩
      exact Submodule.subset_span ⟨hx,(alternatives _ _ _ _ _ _).mpr (Or.inl ha)⟩
    · rintro x ⟨hx,ha⟩
      exact Submodule.subset_span ⟨hx,(alternatives _ _ _ _ _ _).mpr (Or.inr ha)⟩

omit [Fintype I] in
theorem stay_in : inside s W r y P d ≤ P := sup_le inf_le_left inf_le_left

omit [Fintype I] in
theorem stay_fiber : inside s W r y P d ≤ fiber s W r y d :=
  sup_le_sup inf_le_right inf_le_right

omit [Fintype I] in
theorem step_inside (A : Motion K I) :
    A.step s W r y d ≤ inside s W r y (A.plane y) d :=
  sup_le_sup (le_inf A.read_le A.read_sub) (le_inf A.read_le A.read_sub)

omit [Fintype I] in
theorem inside_mono (h : d ≤ e) : inside s W r y P d ≤ inside s W r y P e :=
  sup_le_sup (inf_le_inf le_rfl (mono _ _ _ _ h)) (inf_le_inf le_rfl (mono _ _ _ _ (by omega)))

omit [Fintype I] in
theorem generated_inside (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K)
    (P : Space K I) (d : ℤ) :
    inside s W r y (inside s W r y P d) d = inside s W r y P d :=
  le_antisymm stay_in
    (sup_le (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
      (le_sup_of_le_right (le_inf le_sup_right inf_le_right)))

omit [Fintype I] in
theorem generated_fiber (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) :
    inside s W r y (fiber s W r y d) d = fiber s W r y d :=
  le_antisymm stay_in (sup_le_sup (le_inf le_sup_left le_rfl) (le_inf le_sup_right le_rfl))

theorem inside_full (h : covers r m) (s : Finset K) (W : Reports K I) (y : K)
    (P : Space K I) : inside s W r y P ((width s m:ℤ)-m) = P := by
  apply le_antisymm stay_in
  unfold inside
  by_cases hy : y ∈ s
  · apply le_sup_of_le_right
    have hc := card_erase_add_one hy
    rw [show (width s m:ℤ)-m-1 = (width (s.erase y) m:ℤ)-m by unfold width; omega,
      ← fiber_fresh (notMem_erase y s),finish_full h,inf_top_eq]
  apply le_sup_of_le_left
  rw [← fiber_fresh hy,finish_full h,inf_top_eq]

end MathLab.Recovery

