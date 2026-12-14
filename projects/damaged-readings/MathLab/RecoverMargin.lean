module

public import MathLab.RecoverOptimal

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {u d : ℤ} {y : K}

/-- Sum losses across consecutive levels. The comparison point is allowed
to depend on the degree. Joint fit dimensions do not depend on that point. -/
theorem compare_motion (A : Motion K I) (s : Finset K) (W : Reports K I) (r : I → ℤ)
    (u : ℤ) (n : ℕ) (z : ℤ → K) :
    (∑ i ∈ range n,
        missing (fiber s W r (z (u+i)) (u+i)) (A.plane (z (u+i)))) +
      finrank K (A.joint s W r (u+n-1)) ≤ finrank K (fits s W r (u+n-1)) := by
  induction n with
  | zero =>
    rw [range_zero, sum_empty, zero_add]
    exact Submodule.finrank_mono inf_le_left
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,show u+((n:ℤ)+1)-1 = u+n by omega]
    let x := z (u+n)
    have hr := restore (fiber s W r x (u+n)) (A.plane x)
    rw [inf_comm] at hr
    have hs := A.increase s x W r (u+n)
    have hle := Submodule.finrank_mono
      (A.step_le (s := s) (W := W) (r := r) (d := u+n) (y := x))
    have hf := difference s x W r (u+n)
    unfold x at hr hs hle hf
    omega

theorem compare_price (A : Motion K I) (s : Finset K) (W : Reports K I) (r : I → ℤ)
    (u : ℤ) (n : ℕ) (z : ℤ → K) :
    (A.rank:ℤ) * (u+n) - finrank K (fits s W r (u+n-1)) +
      ((∑ i ∈ range n, missing (fiber s W r (z (u+i)) (u+i)) (A.plane (z (u+i)))) : ℕ) ≤
      A.price s W r := by
  have h := compare_motion A s W r u n z
  have q := A.saving s W r (u+n-1)
  rw [sub_add_cancel] at q
  omega

/-- At every rank reached by the filtration, a band of length L
gives a penalty of at least L per disagreement dimension, at every
point, even directly on a faulty measurement. -/
theorem margin (A : Motion K I) (n : ℕ) (ht : u + n = d+1)
    (hk : A.rank = (best s W r d).rank)
    (hc : ∀ e, u ≤ e → e ≤ d → fiber s W r y e = fiber s W r y d) :
    (best s W r d).price s W r +
      (n:ℤ) * missing (fiber s W r y d) (A.plane y) ≤ A.price s W r := by
  have h := compare_price A s W r u n (fun _ => y)
  have hs : (∑ i ∈ range n, missing (fiber s W r y (u+i)) (A.plane y)) =
      n * missing (fiber s W r y d) (A.plane y) := by
    rw [sum_congr (s₂ := range n) (g := fun _ => missing (fiber s W r y d) (A.plane y))
      rfl (fun i hi => by rw [hc _ (by omega) (by have := mem_range.mp hi; omega)])]
    rw [sum_const,card_range,smul_eq_mul]
  rw [exact_price,← hk]
  rw [hs,Nat.cast_mul,ht,add_sub_cancel_right] at h
  exact h

theorem unique_plane (A : Motion K I)
    (hk : A.rank = (best s W r d).rank)
    (he : A.price s W r ≤ (best s W r d).price s W r) (y : K) :
    A.plane y = fiber s W r y d := by
  have hm := margin (y := y) (u := d) A 1 (by simp) hk
    (fun e h₁ h₂ => by rw [le_antisymm h₂ h₁])
  rw [Nat.cast_one,one_mul] at hm
  symm
  refine Submodule.eq_of_le_of_finrank_eq (missing_zero.mp (by omega)) ?_
  rw [A.rank_eq,hk,← (best s W r d).rank_eq y,best_value]

end MathLab.Recovery

