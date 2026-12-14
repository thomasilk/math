module

public import MathLab.RecoverArea

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {m t : ℕ}
    {P Q V : Space K I} {y : K} {x : I → K}

theorem takes (P V : Space K I) : missing P V + finrank K V = finrank K (P ⊔ V : Space K I) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq P V
  have := restore P V
  omega

theorem unchanged (Q : Space K I) (hx : x ∈ V) :
    missing (withLine Q x) V = missing Q V := by
  have hg : withLine Q x ⊔ V = Q ⊔ V := by
    rw [withLine,sup_assoc,sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)]
  exact Nat.add_right_cancel ((takes _ _).trans (congrArg (fun U : Space K I => finrank K U) hg
    |>.trans (takes _ _).symm))

theorem extra (h : Q ≤ P) (hx : x ∈ P) (hn : x ∉ Q) (hl : P ⊓ V ≤ Q) :
    missing (withLine Q x) V = missing Q V + 1 := by
  have hp : withLine Q x ≤ P := sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  have he : withLine Q x ⊓ V = Q ⊓ V :=
    le_antisymm (le_inf ((inf_le_inf hp le_rfl).trans hl) inf_le_right) (inf_le_inf le_sup_left le_rfl)
  have ht := restore (withLine Q x) V
  rw [he,withLine_dim hn] at ht
  have hu := restore Q V
  omega

theorem area_step (h : Q ≤ P) (hx : x ∈ P) (hn : x ∉ Q)
    (hb : t ≤ width s m) (hi : x ∈ fiber s W r y (t-m))
    (hl : ∀ i : ℕ, i < t → P ⊓ fiber s W r y (i-m) ≤ Q) :
    area s W r m y (withLine Q x) = area s W r m y Q + ((t:ℤ)-m) := by
  let F (i : ℕ) := fiber s W r y (i-m)
  have he (i : ℕ) :
      missing (withLine Q x) (F i) = missing Q (F i) + (if i < t then 1 else 0) := by
    split
    · next a => exact extra h hx hn (hl i a)
    · next a =>
      rw [add_zero]
      exact unchanged _ (fiber_mono s W r y (show (t:ℤ)-m ≤ i-m by omega) hi)
  have hh : ∑ i ∈ range (width s m), (if i < t then 1 else 0 : ℕ) = t := by
    have hf : ((range (width s m)).filter fun i => i < t) = range t := by
      ext i
      simp only [mem_range,mem_filter]
      omega
    rw [← sum_filter,hf,sum_const,card_range,smul_eq_mul,mul_one]
  unfold area
  change (((∑ i ∈ range (width s m), missing (withLine Q x) (F i)) : ℕ):ℤ) - _ =
    (((∑ i ∈ range (width s m), missing Q (F i)) : ℕ):ℤ) - _ + _
  simp_rw [he]
  rw [sum_add_distrib,hh,withLine_dim hn,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  omega

/-- Locate the first level at which a desired direction outside the
currently attained space can be added. -/
theorem enter (h : covers r m) (s : Finset K) (W : Reports K I) (y : K)
    (hn : ¬ P ≤ Q) :
    ∃ t : ℕ, t ≤ width s m ∧
      (∃ x ∈ P, x ∉ Q ∧ x ∈ fiber s W r y (t-m)) ∧
       ∀ i : ℕ, i < t → P ⊓ fiber s W r y (i-m) ≤ Q := by
  let R (i : ℕ) := ¬ P ⊓ fiber s W r y (i-m) ≤ Q
  have hr : R (width s m) := by
    unfold R
    rw [finish_full h,inf_top_eq]
    exact hn
  have hs : ∃ i, R i := ⟨_,hr⟩
  refine ⟨Nat.find hs,Nat.find_min' hs hr,?_,fun i hi => not_not.mp (Nat.find_min hs hi)⟩
  by_contra! hq
  exact Nat.find_spec hs (fun x hx => by_contra fun hnx => hq x hx.1 hnx hx.2)

end MathLab.Recovery

