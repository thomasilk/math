module

public import MathLab.RecoverDichotomy

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {m : ℕ}
    {P : Space K I} {y : K}

/-- Number of available directions at each level constrained to P,
accumulated over the first t steps of the shifted filtration. -/
def tally (s : Finset K) (W : Reports K I) (r : I → ℤ) (m : ℕ)
    (y : K) (P : Space K I) (t : ℕ) :=
  ∑ i ∈ range t, finrank K (inside s W r y P (i-m))

def invoice (s : Finset K) (W : Reports K I) (r : I → ℤ) (m : ℕ)
    (y : K) (P : Space K I) (t : ℕ) : ℤ :=
  (finrank K P : ℤ) * ((t:ℤ)-m) - tally s W r m y P t

theorem limit_invoice (h : covers r m) (A : Motion K I) (s : Finset K) (W : Reports K I)
    (y : K) (t : ℕ) :
    invoice s W r m y (A.plane y) t ≤ A.price s W r := by
  have hl : finrank K (A.joint s W r (t-m-1)) ≤ tally s W r m y (A.plane y) t := by
    unfold tally
    induction t with
    | zero =>
      rw [show ((0:ℕ):ℤ)-m-1 = -(m:ℤ)-1 by omega,Motion.joint,first_empty h,bot_inf_eq,finrank_bot]
      exact Nat.zero_le _
    | succ t ih =>
      have ht := A.increase s y W r (t-m)
      have he := Submodule.finrank_mono
        (step_inside (s := s) (W := W) (y := y) (r := r) (d := t-m) A)
      rw [sum_range_succ,Nat.cast_succ,show (t:ℤ)+1-m-1=t-m by omega]
      omega
  have hh := A.saving s W r (t-m-1)
  rw [sub_add_cancel] at hh
  rw [invoice,A.rank_eq]
  omega

/-- Greedily attain every partial sum by fitting the directions in P
that have arrived so far. -/
theorem walk_inside (h : covers r m) (s : Finset K) (W : Reports K I)
    (y : K) (P : Space K I) (t : ℕ) :
    ∃ A : Motion K I, A.plane y = inside s W r y P (t-m-1) ∧
      A.price s W r ≤ (A.rank:ℤ) * ((t:ℤ)-m) - tally s W r m y P t := by
  induction t with
  | zero =>
    obtain ⟨A,hz,hA⟩ := first_model h s W y
    refine ⟨A,?_,?_⟩
    · rw [hz,show ((0:ℕ):ℤ)-m-1 = -(m:ℤ)-1 by omega]
      exact le_antisymm bot_le (stay_fiber.trans (start_zero h s W y).le)
    rw [hA,← A.rank_eq y,hz]
    simp [area,tally,missing]
  | succ n ih =>
    obtain ⟨A,hA,hc⟩ := ih
    let Q := inside s W r y P (n-m)
    have hp : A.plane y ≤ Q := hA.le.trans (inside_mono (by omega))
    have hr := Submodule.finrank_mono hp
    rw [A.rank_eq] at hr
    obtain ⟨B,_,hb,hk,hp'⟩ := climb (generated_inside s W r y P (n-m)) hp hr le_rfl
    have he : B.plane y = Q := Submodule.eq_of_le_of_finrank_eq hb ((B.rank_eq _).trans hk)
    refine ⟨B,?_,?_⟩
    · rw [Nat.cast_succ,show (n:ℤ)+1-m-1=n-m by omega]
      exact he
    have ht : tally s W r m y P n.succ = tally s W r m y P n + finrank K Q :=
      sum_range_succ _ _
    rw [ht,hk,Nat.cast_succ,Nat.cast_add,show (n:ℤ)+1-m=n-m+1 by omega,mul_add,mul_one]
    change B.price s W r - (finrank K Q:ℤ)*((n:ℤ)-m) ≤ _ at hp'
    omega

theorem invoice_optimal (h : covers r m) (s : Finset K) (W : Reports K I)
    (y : K) (P : Space K I) :
    forced s W r m y P = invoice s W r m y P (width s m) := by
  let n := width s m
  obtain ⟨A,hA,hc⟩ := walk_inside h s W y P (n+1)
  have he : inside s W r y P (n-m) = P := inside_full h _ _ _ _
  rw [Nat.cast_add,Nat.cast_one,show (n:ℤ)+1-m-1=n-m by omega,he] at hA
  have ht : tally s W r m y P (n+1) = tally s W r m y P n + finrank K P := by
    rw [tally,sum_range_succ,he]
    rfl
  rw [ht,← A.rank_eq y,hA,Nat.cast_add,Nat.cast_add,Nat.cast_one,
    show (n:ℤ)+1-m=n-m+1 by omega,mul_add,mul_one] at hc
  obtain ⟨⟨B,hb,hp⟩,hl⟩ := forced_optimum h s W y P
  have hv := limit_invoice h B s W y n
  rw [hb,hp] at hv
  apply le_antisymm _ hv
  refine (hl A hA).trans ?_
  change A.price s W r ≤ (finrank K P:ℤ) * ((n:ℤ)-m) - tally s W r m y P n
  omega

end MathLab.Recovery

