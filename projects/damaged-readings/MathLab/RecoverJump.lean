module

public import MathLab.RecoverExtra

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ} {y : K} {P : Space K I}

/-- Candidate value for a rank k between the ranks at d-1 and d. -/
def floorPrice (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) (k : ℕ) :=
  (k:ℤ)*d - finrank K (fits s W r (d-1))

theorem jump_bound (A : Motion K I) (s : Finset K) (W : Reports K I)
    (r : I → ℤ) (d : ℤ) (y z : K) :
    floorPrice s W r d A.rank + missing (fiber s W r y (d-1)) (A.plane y)
      + missing (A.plane z) (fiber s W r z d) ≤ A.price s W r := by
  have h₁ := compare_motion A s W r (d-1) 1 (fun _ => y)
  rw [sum_range_one,Nat.cast_zero,add_zero,show d-1+((1:ℕ):ℤ)-1=d-1 by omega] at h₁
  have h₂ := A.increase s z W r d
  have he := A.saving s W r d
  have hr := restore (A.plane z) (fiber s W r z d)
  rw [A.rank_eq] at hr
  have hl := Submodule.finrank_mono (A.step_le (s := s) (W := W) (r := r) (d := d) (y := z))
  unfold floorPrice
  rw [mul_add,mul_one] at he
  omega

theorem floor_bound (A : Motion K I) (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    floorPrice s W r d A.rank ≤ A.price s W r := by
  have := jump_bound A s W r d 0 0
  omega

/-- An optimum reaching the benchmark fits between the two consecutive
answers at EVERY position, including the original samples. -/
theorem between (A : Motion K I) (he : A.price s W r ≤ floorPrice s W r d A.rank) (x : K) :
    fiber s W r x (d-1) ≤ A.plane x ∧ A.plane x ≤ fiber s W r x d := by
  have hb := jump_bound A s W r d x x
  exact ⟨missing_zero.mp (by omega),missing_zero.mp (by omega)⟩

def chooseAt (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) (y : K)
    (P : Space K I) : Motion K I := best (insert y s) (addAt W y P) r d

/-- Every intermediate plane at an unused location occurs in an optimal
motion. This includes ranks skipped by the decoding filtration. -/
theorem attain (h : y ∉ s) (hl : fiber s W r y (d-1) ≤ P) (hr : P ≤ fiber s W r y d) :
    let A := chooseAt s W r d y P
    A.plane y = P ∧ A.rank = finrank K P ∧
      A.price s W r = floorPrice s W r d (finrank K P) := by
  let A := chooseAt s W r d y P
  have hc : A.plane y = P := (best_value _ _ _ _ _).trans (insert_value h hl hr)
  have hk : A.rank = finrank K P := by rw [← A.rank_eq y,hc]
  refine ⟨hc,hk,?_⟩
  have hh := added_rank (W := W) (r := r) (d := d) (P := P) h
  have hd := difference s y W r d
  have hx := restore (fiber s W r y d) P
  rw [inf_eq_right.mpr hr] at hx
  have hp : A.price s W r = (A.rank:ℤ)*(d+1) -
      finrank K (fits (insert y s) (addAt W y P) r d) :=
    (insert_cost h A W r hc.le).symm.trans (exact_price _ _ _ _)
  rw [hk,mul_add,mul_one] at hp
  exact hp.trans (by unfold floorPrice; omega)

theorem possible_iff (h : y ∉ s) :
    (∃ A : Motion K I, A.plane y = P ∧ A.price s W r = floorPrice s W r d A.rank) ↔
    fiber s W r y (d-1) ≤ P ∧ P ≤ fiber s W r y d := by
  constructor
  · rintro ⟨A,rfl,hA⟩
    exact between A hA.le y
  rintro ⟨hl,hr⟩
  obtain ⟨h₁,h₂,h₃⟩ := attain h hl hr
  exact ⟨_,h₁,h₃.trans (by rw [h₂])⟩

end MathLab.Recovery

