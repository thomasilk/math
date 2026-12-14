module

public import MathLab.RecoverClimb

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ}
    {P : Space K I} {y : K} {A : Motion K I} {k : ℕ}

/-- An optimal system supplies every attainable direction at the
chosen point by actual values or first derivatives in the system. -/
theorem supply_all (A : Motion K I) (ha : A.price s W r = floorPrice s W r d A.rank)
    (y : K) : A.step s W r y d = A.plane y := by
  have h := A.saving s W r d
  have hg := A.increase s y W r d
  have hl : finrank K (A.joint s W r (d-1)) ≤ finrank K (fits s W r (d-1)) :=
    Submodule.finrank_mono inf_le_left
  rw [ha,floorPrice,mul_add,mul_one] at h
  have hle := A.step_le (s := s) (y := y) (r := r) (W := W) (d := d)
  have hp := hle.trans inf_le_left
  have hq := Submodule.finrank_mono hp
  refine Submodule.eq_of_le_of_finrank_eq hp ?_
  rw [A.rank_eq] at hq ⊢
  omega

theorem grow_best (hg : inside s W r y P d = P) (hp : A.plane y ≤ P)
    (ha : A.price s W r = floorPrice s W r d A.rank)
    (hl : A.rank ≤ k) (hr : k ≤ finrank K P) :
    ∃ B : Motion K I, A.plane y ≤ B.plane y ∧ B.plane y ≤ P ∧ B.rank = k ∧
      B.price s W r = floorPrice s W r d B.rank := by
  obtain ⟨B,hb,hw,hk,hc⟩ := climb hg hp hl hr
  refine ⟨B,hb,hw,hk,le_antisymm ?_ (floor_bound _ _ _ _ _)⟩
  rw [← hk] at hc
  unfold floorPrice at ha ⊢
  omega

theorem low_price (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    (best s W r (d-1)).price s W r = floorPrice s W r d (best s W r (d-1)).rank := by
  rw [exact_price,sub_add_cancel,floorPrice]

/-- Existence without requiring even one unused evaluation point.
The dimension may be skipped by the filtration. -/
theorem every_rank (hg : inside s W r y P d = P) (hp : fiber s W r y (d-1) ≤ P)
    (hl : finrank K (fiber s W r y (d-1)) ≤ k) (hr : k ≤ finrank K P) :
    ∃ B : Motion K I, B.plane y ≤ P ∧ B.rank = k ∧
      B.price s W r = floorPrice s W r d B.rank := by
  let A := best s W r (d-1)
  have hm : A.plane y = fiber s W r y (d-1) := best_value _ _ _ _ _
  have ha : A.rank ≤ k := by rw [← A.rank_eq y,hm]; exact hl
  obtain ⟨B,_,hB,hk,hc⟩ := grow_best hg (hm.le.trans hp) (low_price _ _ _ _) ha hr
  exact ⟨B,hB,hk,hc⟩

/-- Characterization at all targets. This is the exact refinement of
the interval description at a sampled position. -/
theorem all_optima (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ)
    (y : K) (P : Space K I) :
    (∃ A : Motion K I, A.plane y = P ∧ A.price s W r = floorPrice s W r d A.rank) ↔
    fiber s W r y (d-1) ≤ P ∧ inside s W r y P d = P := by
  constructor
  · rintro ⟨C,rfl,hc⟩
    exact ⟨(between C hc.le y).1,le_antisymm stay_in ((supply_all C hc y).ge.trans (step_inside C))⟩
  rintro ⟨hp,hg⟩
  obtain ⟨B,hb,hk,hc⟩ := every_rank hg hp (Submodule.finrank_mono hp) le_rfl
  exact ⟨B,Submodule.eq_of_le_of_finrank_eq hb ((B.rank_eq _).trans hk),hc⟩

end MathLab.Recovery

