module

public import MathLab.RecoverMargin

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ} {y : K} {P : Space K I}

/-- Add one extra report at an unused point. -/
def addAt (W : Reports K I) (y : K) (P : Space K I) : Reports K I :=
  Function.update W y P

omit [Fintype I] in
theorem same_fits (h : y ∉ s) :
    fits s (addAt W y P) r d = fits s W r d := by
  ext f
  rw [mem_fits,mem_fits]
  refine and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun ha => ?_)
  rw [addAt,update_of_ne (ne_of_mem_of_not_mem ha h)]

omit [Fintype I] in
theorem added_fits (h : y ∉ s) :
    fits (insert y s) (addAt W y P) r d = fits s W r d ⊓ P.comap (atPoint y) := by
  rw [← same_fits (W := W) (P := P) h]
  ext f
  simp [mem_fits,Submodule.mem_inf,addAt,and_comm,and_left_comm]

theorem added_rank (h : y ∉ s) :
    missing (fiber s W r y d) P +
      finrank K (fits (insert y s) (addAt W y P) r d) = finrank K (fits s W r d) := by
  rw [added_fits h,fiber_fresh h]
  exact one_condition _ _ _

omit [Fintype I] in
theorem inserted (h : y ∉ s) :
    fiber (insert y s) (addAt W y P) r y d =
      (fiber s W r y d ⊓ P) ⊔ fiber s W r y (d-1) := by
  rw [fiber,recover_constraints _ (mem_insert_self _ _),erase_insert h,
    fiber_fresh h,fiber_fresh h,window,window,window,window,
    same_fits h,same_fits h,addAt,update_self]

omit [Fintype I] in
theorem insert_value (h : y ∉ s)
    (hl : fiber s W r y (d-1) ≤ P) (hr : P ≤ fiber s W r y d) :
    fiber (insert y s) (addAt W y P) r y d = P := by
  rw [inserted h,inf_eq_right.mpr hr,sup_eq_left.mpr hl]

theorem insert_cost (h : y ∉ s) (A : Motion K I) (W : Reports K I) (r : I → ℤ)
    (hc : A.plane y ≤ P) :
    A.price (insert y s) (addAt W y P) r = A.price s W r := by
  have he : (∑ a ∈ s, missing (A.plane a) (addAt W y P a)) =
      ∑ a ∈ s, missing (A.plane a) (W a) := by
    refine sum_congr rfl fun a ha => ?_
    rw [addAt,update_of_ne (ne_of_mem_of_not_mem ha h)]
  rw [Motion.price, Motion.price, Motion.errors, Motion.errors, sum_insert h,he,
    addAt,update_self,missing_zero.mpr hc,zero_add]

end MathLab.Recovery

