module

public import MathLab.FieldLift

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ} {ι : Type} {z : ι → ℂ}

/-- Algebraic closure at each height after adjoining all exponentials
of the preceding field. -/
def height (K : IntermediateField ℚ ℂ) : ℕ → IntermediateField ℚ ℂ
  | 0 => K
  | n+1 => stage (height K n).toSubmodule

theorem height_mono (K : IntermediateField ℚ ℂ) : Monotone (height K) :=
  monotone_nat_of_le_succ (fun _ _ h => inside_stage h)

theorem Rigid.next (r : Rigid M K) (n : ℕ) :
    Rigid (height K n).toSubmodule (height K (n+1)) := by
  induction n with
  | zero => exact r.rise
  | succ n ih => exact ih.rise

/-- At each step index the new variables by all nonempty finite products
of the previous variables. Multiplicities are allowed and order is ignored. -/
def layer (ι : Type) : ℕ → Type
  | 0 => ι
  | n+1 => {m : layer ι n →₀ ℕ // m ≠ 0}

def liftValues (z : ι → ℂ) : ∀ n : ℕ, layer ι n → ℂ
  | 0 => z
  | n+1 => fun m => exp (m.val.prod (fun i a => liftValues z n i ^ a))

def stackValues (z : ι → ℂ) (i : Σ n, layer ι n) : ℂ := liftValues z i.1 i.2

theorem lift_height (hz : ∀ i, z i ∈ height K 1) (n : ℕ) :
    ∀ i, liftValues z n i ∈ height K (n+1) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    intro i
    exact exp_stage (N := (height K (n+1)).toSubmodule) (lift_mem ih i.val)

theorem lift_layer (hd : Discrepancy) (r : Rigid M K) (hz : ∀ i, z i ∈ height K 1)
    (hi : AlgebraicIndependent K z) (n : ℕ) :
    AlgebraicIndependent (height K n) (liftValues z n) := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    exact lift_independent hd (r.next n) (lift_height hz n) ih
      (fun i : layer ι (n+1) => i.val) Subtype.val_injective (fun i => i.property)

/-- One family over all heights, retaining every intermediate variable. -/
theorem lift_all (hd : Discrepancy) (r : Rigid M K) (hz : ∀ i, z i ∈ height K 1)
    (hi : AlgebraicIndependent K z) : AlgebraicIndependent K (stackValues z) :=
  stack_all (w := stackValues z) (height_mono K) (lift_height hz) (lift_layer hd r hz hi)

end MathLab.ClosedTuples

