module

public import MathLab.FieldMonomials
public import MathLab.FieldRealTree

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open MvPolynomial Finsupp
local notation "F" => Liouvillian

theorem node_log (w : List ℕ) : nodes w ∈ W := by
  induction w with
  | nil =>
    apply root_log
    rw [nodes_empty,add_sub_cancel_left]
    exact (2 : F).property
  | cons i w h =>
    rw [mem_W,nodes_cons]
    exact A.add_mem (W_mem_A h) (elementary_A (oddShift i).property)

/-- One coordinate for every finitely supported array of exponents of total
degree at least two. -/
abbrev Nonlinear (ι : Type) := {e : ι →₀ ℕ // 2 ≤ e.degree}

def waves {ι : Type} (x : ι → ℂ) (e : Nonlinear ι) : ℂ :=
  exp (e.val.prod (fun i n => x i ^ n))

/-- The extra exponential family is independent even over A. -/
theorem waves_independent {ι : Type} {x : ι → ℂ} (hd : Discrepancy)
    (hx : ∀ i, x i ∈ W) (hi : AlgebraicIndependent F x) :
    AlgebraicIndependent A (waves x) := by
  have hh := monomials hd hx hi (fun e : Nonlinear ι => e.val)
    Subtype.val_injective (fun e => e.property)
  simp_rw [eval_one] at hh
  exact hh

/-- All nodes together with the exponential of every distinct nonlinear
monomial in the nodes. No finite polynomial relation over F is possible. -/
theorem combined (hd : Discrepancy) :
    AlgebraicIndependent F (Sum.elim (waves nodes) nodes) :=
  together node_log (tree_independent hd)
    (waves_independent hd node_log (tree_independent hd))

end MathLab.ClosedTuples

