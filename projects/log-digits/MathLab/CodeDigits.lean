module

public import MathLab.CodeCycles

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function Complex
variable {ι : Type} {p : ι → ι} {a : ι → ℕ} {i j : ι}
local notation "F" => Liouvillian

theorem number_W (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) : number hp a i ∈ W := by
  let O := Set.range (fun n : ℕ => p^[n] i)
  let S := number hp a '' O
  have hs : Closed S := by
    refine ⟨(hp i).image _,?_⟩
    rintro _ ⟨j,⟨n,rfl⟩,rfl⟩
    rw [read_exp]
    apply member_alg
    apply (base S).add_mem _ (elementary_le _ (offset _).property)
    apply mem_base
    exact ⟨_,⟨n+1,iterate_succ_apply' p n i⟩,rfl⟩
  exact hs.input_W ⟨i,⟨0,rfl⟩,rfl⟩

theorem number_E (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) :
    exp (number hp a i) ∈ E := by
  rw [read_exp]
  exact E.add_mem (W_E (number_W hp a _)) (F_E (offset _).property)

theorem real_exp_inj {x y : ℝ} (h : exp (x : ℂ) = exp (y : ℂ)) : (x : ℂ) = (y : ℂ) := by
  rw [← ofReal_exp,← ofReal_exp,ofReal_inj,Real.exp_eq_exp] at h
  exact congrArg Complex.ofReal h

/-- Two readings cannot differ by a nonzero element of the elementary field. -/
theorem equal_of_small (hd : Discrepancy) (hp : FiniteOrbits p)
    (h : number hp a i - number hp a j ∈ F) : number hp a i = number hp a j := by
  let c := exp (number hp a i - number hp a j)
  have hc : c ∈ F := (Liouvillian_complete.2 _).mp h
  have he : exp (number hp a i) = c * exp (number hp a j) := by
    rw [show c = _ from exp_sub _ _,div_mul_cancel₀ _ (exp_ne_zero _)]
  apply real_exp_inj
  change exp (number hp a i) = exp (number hp a j)
  rw [read_exp,read_exp] at he ⊢
  exact translates_equal hd (number_E hp a _) (number_E hp a _)
    (number_outside hd hp a _) (number_outside hd hp a _) (offset _).property
    (offset _).property hc he

theorem decode (hd : Discrepancy) (hp : FiniteOrbits p)
    (h : number hp a i = number hp a j) :
    a i = a j ∧ number hp a (p i) = number hp a (p j) := by
  have he := congrArg exp h
  rw [read_exp,read_exp] at he
  have hl : number hp a (p i) - number hp a (p j) ∈ F := by
    rw [show number hp a (p i) - number hp a (p j) =
      (offset (a j) : ℂ) - (offset (a i) : ℂ) from by linear_combination he]
    exact Liouvillian.sub_mem (offset _).property (offset _).property
  have hh := equal_of_small hd hp hl
  rw [hh] at he
  have hm : offset (a i) = offset (a j) := Subtype.ext (add_left_cancel he)
  exact ⟨Nat.cast_injective (R := F) (add_right_cancel hm),hh⟩

theorem digit_test (hd : Discrepancy) (hp : FiniteOrbits p) :
    number hp a i = number hp a j ↔ digits p a i = digits p a j := by
  refine ⟨fun h => ?_,fun h => congrArg Complex.ofReal (value_congr hp h)⟩
  have hh (n : ℕ) : number hp a (p^[n] i) = number hp a (p^[n] j) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact (decode hd hp ih).2
  exact funext fun n => (decode hd hp (hh n)).1

end MathLab.LogCode

