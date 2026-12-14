module

public import MathLab.FieldRoots
public import MathLab.FieldGrow

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι : Type} {z : ι → ℂ}
local notation "F" => Liouvillian

/-- A directed forest, with a loop at every root. A labelled edge from i to
its parent p carries the equation exp(z i) = z p + a i. -/
structure Forest (z : ι → ℂ) where
  level : ι → ℕ
  p : ι → ι
  a : ι → F
  root : ∀ i, level i = 0 → p i = i
  up : ∀ i, 0 < level i → level (p i) < level i
  edge : ∀ i, exp (z i) = z (p i) + (a i : ℂ)
  separate : Function.Injective (fun i => (p i,a i))
  outside : ∀ i, level i = 0 → z i ∉ F
  distinct : ∀ i j, level i = 0 → level j = 0 → exp (z i) = exp (z j) → i = j

namespace Forest

variable (f : Forest z)
include f

theorem label_root (i : ι) (hi : f.level i = 0) : exp (z i) - z i ∈ F := by
  rw [f.edge, f.root i hi,add_sub_cancel_left]
  exact (f.a i).property

theorem step {i : ι} {n : ℕ} (hi : f.level i ≤ n+1) : f.level (f.p i) ≤ n := by
  rcases Nat.eq_zero_or_pos (f.level i) with h|h
  · rw [f.root i h,h]
    exact Nat.zero_le _
  · have := f.up i h
    omega

theorem all_log (i : ι) : z i ∈ W := by
  suffices hh : ∀ n : ℕ, ∀ j, f.level j ≤ n → z j ∈ W from hh _ _ le_rfl
  intro n
  induction n with
  | zero =>
    intro j h
    exact root_log (f.label_root j (Nat.eq_zero_of_le_zero h))
  | succ n ih =>
    intro j h
    rw [mem_W,f.edge]
    exact A.add_mem (W_mem_A (ih _ (f.step h))) (elementary_A (f.a j).property)

theorem bounded (hd : Discrepancy) (n : ℕ) {T : Set ι} (ht : T.Finite)
    (hl : ∀ i ∈ T, f.level i ≤ n) :
    AlgebraicIndependent F (fun i : T => z i) := by
  induction n generalizing T with
  | zero =>
    have h (i : T) : f.level i = 0 := Nat.eq_zero_of_le_zero (hl i i.property)
    exact roots hd (fun i : T => f.label_root i (h i)) (fun i => f.outside i (h i))
      (fun i j he => Subtype.ext (f.distinct i j (h i) (h j) he))
  | succ n ih =>
    let U := f.p '' T
    have hu : U.Finite := ht.image f.p
    let _ : Finite U := hu
    have hb : ∀ i ∈ U, f.level i ≤ n := by
      rintro _ ⟨i,hi,rfl⟩
      exact f.step (hl i hi)
    let p' : T → U := fun i => ⟨f.p i,Set.mem_image_of_mem _ i.property⟩
    refine grow hd (fun i : U => f.all_log i) (ih hu hb) p' (fun i => f.a i) ?_
      (fun i => f.edge i)
    intro i j h
    exact Subtype.ext (f.separate (congrArg (fun t : U × F => (t.1.val,t.2)) h))

/-- The whole forest is independent, including all the root values. -/
theorem independent (hd : Discrepancy) : AlgebraicIndependent F z := by
  apply algebraicIndependent_of_finite_type
  intro T ht
  obtain ⟨n,hn⟩ := (ht.image f.level).bddAbove
  exact f.bounded hd n ht (fun i hi => hn (Set.mem_image_of_mem _ hi))

end Forest

end MathLab.ClosedTuples

