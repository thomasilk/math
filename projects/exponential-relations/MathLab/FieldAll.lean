module

public import MathLab.FieldHeights
public import MathLab.FieldCombined

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι : Type} {z : ι → ℂ}
local notation "F" => Liouvillian

/-- All nonlinear monomials at the first step, all nonconstant monomials
at every subsequent step, and their exponentials at every height. -/
theorem waves_all (hd : Discrepancy) (hz : ∀ i, z i ∈ W)
    (hi : AlgebraicIndependent F z) :
    AlgebraicIndependent A (stackValues (waves z)) := by
  apply lift_all hd (rigid_A hd) _ (waves_independent hd hz hi)
  intro j
  exact exp_stage (N := A.toSubmodule) (lift_mem (fun i => W_mem_A (hz i)) j.val)

theorem all_layers (hd : Discrepancy) (hz : ∀ i, z i ∈ W)
    (hi : AlgebraicIndependent F z) :
    AlgebraicIndependent F (Sum.elim (stackValues (waves z)) z) :=
  together hz hi (waves_all hd hz hi)

/-- Concrete alphabet. Start at the unique positive solution of exp(x)=x+2.
Take real logs after shifting by positive odd integers. From these nodes,
iterate the monomial and exponential construction without a height bound. -/
theorem tree_all (hd : Discrepancy) :
    AlgebraicIndependent F (Sum.elim (stackValues (waves nodes)) nodes) :=
  all_layers hd node_log (tree_independent hd)

end MathLab.ClosedTuples

