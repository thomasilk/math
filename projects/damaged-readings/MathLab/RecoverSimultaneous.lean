module

public import MathLab.RecoverStability

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W U : Reports K I} {A B : Space K I} {r : I → ℤ} {d : ℤ}

theorem split (A B : Space K I) :
    distance A (A ⊓ B) + distance B (A ⊓ B) = distance A B := by
  have hl := missing_zero.mpr (show A ⊓ B ≤ A from inf_le_left)
  have hr := missing_zero.mpr (show A ⊓ B ≤ B from inf_le_right)
  rw [distance,distance,distance,hl,hr,Nat.add_zero,Nat.add_zero]
  unfold missing
  rw [← inf_assoc B A B,inf_right_comm B A B,inf_idem,← inf_assoc A A,inf_idem]

theorem split_changes (s : Finset K) (W U : Reports K I) :
    changes s W (W ⊓ U) + changes s U (W ⊓ U) = changes s W U := by
  unfold changes
  rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ => split (W a) (U a)

/-- For comparable reports, checking one location suffices for equality
of two fibers as functions of the prediction point. -/
theorem one_site (h : ∀ a ∈ s, U a ≤ W a) (z y : K)
    (he : fiber s W r z d = fiber s U r z d) :
    fiber s W r y d = fiber s U r y d := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (fiber_reports h)
  rw [uniform_rank s y z U,uniform_rank s y z W,he]

/-- A budget of D dimensions changes at most D levels, simultaneously
for all prediction points, even if the set of points is infinite. -/
theorem simultaneous (s : Finset K) (W U : Reports K I) (r : I → ℤ) (t : Finset ℤ) :
    (t.filter fun d => ∃ y, fiber s W r y d ≠ fiber s U r y d).card ≤ changes s W U := by
  rw [← split_changes s W U]
  refine le_trans ?_ (Nat.add_le_add (compare_levels s 0 W (W ⊓ U) r t)
    (compare_levels s 0 U (W ⊓ U) r t))
  rw [← sum_add_distrib,card_filter]
  refine sum_le_sum fun d _ => ?_
  split
  · next h =>
      obtain ⟨y,hy⟩ := h
      refine Nat.one_le_iff_ne_zero.mpr fun h0 => hy ?_
      rw [Nat.add_eq_zero_iff,distance_zero,distance_zero] at h0
      exact (one_site (fun _ _ => inf_le_left) 0 y h0.1).trans
        (one_site (fun _ _ => inf_le_right) 0 y h0.2).symm
  · exact Nat.zero_le _

theorem preserves_curve (t : Finset ℤ) {V : Reports K I}
    (ha : ∀ d ∈ t, ∀ y, fiber s W r y d = V y)
    (hh : changes s W U < t.card) :
    ∃ d ∈ t, ∀ y, fiber s U r y d = V y := by
  by_contra! hn
  have hm : (t.filter fun d => ∃ y, fiber s W r y d ≠ fiber s U r y d) = t := by
    apply filter_eq_self.mpr
    intro d hd
    obtain ⟨y,hy⟩ := hn d hd
    exact ⟨y,by rw [ha d hd y];exact hy.symm⟩
  have hx := simultaneous s W U r t
  rw [hm] at hx
  exact hh.not_ge hx

end MathLab.Recovery

