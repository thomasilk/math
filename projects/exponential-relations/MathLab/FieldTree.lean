module

public import MathLab.FieldForest
public import MathLab.CyclePolynomial

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι : Type} {z : List ι → ℂ}
local notation "F" => Liouvillian

/-- An iterated logarithm for every finite word on the shift alphabet.
The root shift is reserved for the loop at the empty word. -/
theorem word_tree (hd : Discrepancy) (b : F) (a : ι → F)
    (hi : Function.Injective a) (ha : ∀ i, a i ≠ b)
    (hr : exp (z []) = z [] + (b : ℂ)) (hn : z [] ∉ F)
    (he : ∀ i w, exp (z (i :: w)) = z w + (a i : ℂ)) :
    AlgebraicIndependent F z := by
  let k (w : List ι) : F := match w with
    | [] => b
    | i :: _ => a i
  have hh : Function.Injective (fun w : List ι => (w.tail,k w)) := by
    intro w v hv
    cases w <;> cases v
    · rfl
    · exact (ha _ (congrArg Prod.snd hv).symm).elim
    · exact (ha _ (congrArg Prod.snd hv)).elim
    · exact congrArg₂ List.cons (hi (congrArg Prod.snd hv)) (congrArg Prod.fst hv)
  let f : Forest z := {
    level := List.length
    p := List.tail
    a := k
    root := by intro i h; rw [List.length_eq_zero_iff.mp h]; rfl
    up := by intro i h; cases i <;> simp_all only [List.length_nil, lt_self_iff_false,
      List.tail_cons,List.length_cons,Nat.lt_add_one]
    edge := by
      intro i
      cases i with
      | nil => exact hr
      | cons i w => exact he i w
    separate := hh
    outside := by intro i h; rwa [List.length_eq_zero_iff.mp h]
    distinct := by
      intro i j h h' _
      exact (List.length_eq_zero_iff.mp h).trans (List.length_eq_zero_iff.mp h').symm }
  exact f.independent hd

open Polynomial in
theorem shifted_root (hd : Discrepancy) {x : ℂ} (b : Numbers) (hn : x ≠ 0)
    (he : exp x = x + (b : ℂ)) : x ∉ F := by
  apply Coupled.outside _ hd
  refine Coupled.of_poly (p := X + C b) hn (by rw [natDegree_X_add_C]; exact one_ne_zero) ?_
  rw [map_add,aeval_X,aeval_C]
  exact he

theorem two_root (hd : Discrepancy) {x : ℂ} (he : exp x = x + 2) : x ∉ F := by
  apply shifted_root hd (2 : Numbers)
  · intro hn
    rw [hn,exp_zero] at he
    norm_num at he
  · exact he

end MathLab.ClosedTuples

