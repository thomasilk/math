import MathLab.DelayClassify
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat

/-! The power set of the residues is in bijection with the closed subspaces invariant under every block. The count includes the zero space and the whole space. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem number {r : ℕ} (hr : 0 < r) (d : ℕ) :
    Nat.card {M : Submodule ℂ Seqs // IsClosed (M : Set Seqs) ∧
      preserves (device d) (injection d) r M} = 2^(r.gcd (d+1)) := by
  let g := r.gcd (d+1)
  let f : (𝒫 (Set.Iio g)) → {M : Submodule ℂ Seqs // IsClosed (M : Set Seqs) ∧
      preserves (device d) (injection d) r M} :=
    fun S => ⟨coordinates g S, coordinates_closed _ _, coordinates_preserved hr d S⟩
  have hh : Function.Bijective f := by
    constructor
    · intro A B he
      exact Subtype.ext (coordinates_unique A.property B.property (congrArg Subtype.val he))
    · intro M
      obtain ⟨S,hS,he⟩ := (classification hr d M).mp M.property
      exact ⟨⟨S,hS⟩,Subtype.ext he.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hh), Nat.card_congr (Equiv.Set.powerset _),
    Nat.card_eq_fintype_card, Fintype.card_set]
  simp [g]

end MathLab.Delay
