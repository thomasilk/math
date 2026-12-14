module

public import MathLab.RecoverRigid

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {m : ℕ} {P : Space K I} {y : K}

theorem start_zero (h : covers r m) (s : Finset K) (W : Reports K I) (y : K) :
    fiber s W r y (-(m:ℤ)-1) = ⊥ := by
  have h₀ := difference s y W r (-(m:ℤ)-1)
  rw [first_empty h,finrank_bot] at h₀
  symm
  exact Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot];omega)

theorem finish_full (h : covers r m) (s : Finset K) (W : Reports K I) (y : K) :
    fiber s W r y ((width s m:ℤ) - m) = ⊤ := by
  let D := fiber s W r y ((width s m:ℤ) - m)
  have he : perp D = ⊥ := by
    unfold D
    rw [← dual,show (s.card:ℤ)-1-((width s m:ℤ)-m)= -(m:ℤ)-1 by unfold width;omega,
        start_zero h.neg]
  have hr := perp_dim D
  rw [he, finrank_bot, add_zero] at hr
  exact Submodule.eq_of_le_of_finrank_eq (show D ≤ ⊤ from le_top)
    (by rw [hr,finrank_top,finrank_pi])

/-- Total deficit of an arbitrary prescribed plane against the level set,
with normalization for the coordinate shifts. -/
def area (s : Finset K) (W : Reports K I) (r : I → ℤ) (m : ℕ) (y : K) (P : Space K I) : ℤ :=
  ((∑ i ∈ range (width s m), missing P (fiber s W r y (i-m))) : ℕ) -
    (finrank K P:ℤ) * m

theorem all_levels (A : Motion K I) (s : Finset K) (W : Reports K I)
    (r : I → ℤ) (m n : ℕ) (z : ℕ → K) :
    (∑ i ∈ range n, missing (A.plane (z i)) (fiber s W r (z i) (i-m))) +
      finrank K (A.joint s W r (n-m-1)) ≤
    A.rank*n + finrank K (A.joint s W r (-(m:ℤ)-1)) := by
  induction n with
  | zero => rw [show ((0:ℕ):ℤ)-m-1 = -(m:ℤ)-1 by omega]; simp
  | succ n ih =>
    have hinc := A.increase s (z n) W r (n-m)
    have hr := restore (A.plane (z n)) (fiber s W r (z n) (n-m))
    rw [A.rank_eq] at hr
    have hle := Submodule.finrank_mono
      (A.step_le (s := s) (W := W) (r := r) (y := z n) (d := n-m))
    rw [sum_range_succ, Nat.mul_succ,Nat.cast_succ,show (n:ℤ)+1-m-1=n-m by omega]
    omega

theorem lower_area (h : covers r m) (A : Motion K I)
    (s : Finset K) (W : Reports K I) (y : K) :
    area s W r m y (A.plane y) ≤ A.price s W r := by
  have h₀ := all_levels A s W r m (width s m) (fun _ => y)
  have he : A.joint s W r (-(m:ℤ)-1) = ⊥ := by rw [Motion.joint,first_empty h,bot_inf_eq]
  rw [he,finrank_bot,add_zero] at h₀
  have hw := A.saving s W r ((width s m:ℤ)-m-1)
  rw [sub_add_cancel,mul_sub,← Nat.cast_mul] at hw
  rw [area,A.rank_eq]
  omega

theorem first_model (h : covers r m) (s : Finset K) (W : Reports K I) (y : K) :
    ∃ A : Motion K I, A.plane y = ⊥ ∧ A.price s W r = area s W r m y ⊥ := by
  let A := best s W r (-(m:ℤ)-1)
  have hz : A.plane y = ⊥ := (best_value _ _ _ _ _).trans (start_zero h _ _ _)
  have hk : A.rank = 0 := by rw [← A.rank_eq y,hz,finrank_bot]
  refine ⟨A,hz,?_⟩
  rw [show A.price s W r = (A.rank:ℤ)*(-(m:ℤ)-1+1) - finrank K (fits s W r (-(m:ℤ)-1))
    from exact_price _ _ _ _,hk,first_empty h]
  simp [area,missing]

end MathLab.Recovery

