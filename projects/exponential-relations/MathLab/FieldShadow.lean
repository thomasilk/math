module

public import MathLab.FieldShifts

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


open Polynomial
variable {ι : Type} {z : ι → ℂ} {x t : ℂ}
local notation "F" => Liouvillian

/-- Among W, taking the algebraic closure of an independent family of logarithms
adds only rational affine combinations. This is the general span test. -/
theorem shadow (hd : Discrepancy) (hz : ∀ i, z i ∈ W) (hi : AlgebraicIndependent F z)
    (hx : x ∈ W) (ha : IsAlgebraic (Algebra.adjoin F (Set.range z)) x) :
    Liouvillian.toSubmodule.mkQ x ∈
      Submodule.span ℚ (Set.range (Liouvillian.toSubmodule.mkQ ∘ z)) := by
  by_contra hn
  have ht := (hi.option_iff_transcendental x).mp (logarithm_independent hd (by
    intro o
    cases o with
    | none => exact hx
    | some i => exact hz i) (by
      apply linearIndependent_option.mpr
      exact ⟨affine hi,hn⟩))
  exact ht ha

theorem shadow_single (hd : Discrepancy) (ht : t ∈ W) (hn : t ∉ F)
    (hx : x ∈ W) (ha : IsAlgebraic (Algebra.adjoin F ({t} : Set ℂ)) x) :
    ∃ q : ℚ, x - q • t ∈ F := by
  let z (_ : Unit) := t
  have hi : AlgebraicIndependent F z :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_small hn)
  have he : Set.range z = {t} := Set.range_const
  have hu := shadow hd (fun _ => ht) hi hx (he ▸ ha)
  have hv : Liouvillian.toSubmodule.mkQ x ∈
      Submodule.span ℚ ({Liouvillian.toSubmodule.mkQ t} : Set (ℂ ⧸ Liouvillian.toSubmodule)) := by
    simpa [z,Function.comp_def] using hu
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨q, (Submodule.Quotient.mk_eq_zero Liouvillian.toSubmodule).mp ?_⟩
  rw [← Submodule.mkQ_apply, map_sub, map_smul, hq, sub_self]

/-- Exactly the elementary constants plus rational multiples of X have
exponentials staying in A after evaluation at t. -/
theorem polynomial_iff (hd : Discrepancy) (ht : t ∈ W) (hn : t ∉ F)
    (p : Polynomial F) :
    exp (aeval t p) ∈ A ↔ ∃ (c : F) (q : ℚ), p = C c + C (q : F) * X := by
  constructor
  · intro hx
    have hu : aeval t p ∈ Algebra.adjoin F ({t} : Set ℂ) :=
      Polynomial.aeval_mem_adjoin_singleton F t (p := p)
    have ha : IsAlgebraic (Algebra.adjoin F ({t} : Set ℂ)) (aeval t p) :=
      isAlgebraic_algebraMap (A := ℂ) (⟨_,hu⟩ : Algebra.adjoin F ({t} : Set ℂ))
    obtain ⟨q,hq⟩ := shadow_single hd ht hn hx ha
    let c : F := ⟨_,hq⟩
    refine ⟨c,q,transcendental_iff_injective.mp (transcendental_small hn) ?_⟩
    rw [map_add, map_mul, aeval_C, aeval_C, map_ratCast, aeval_X]
    change _ = (aeval t p - q • t) + _
    rw [Rat.smul_def, sub_add_cancel]
  · rintro ⟨c,q,rfl⟩
    rw [map_add,map_mul,aeval_C,aeval_C,map_ratCast,aeval_X,← Rat.smul_def]
    exact (mem_W.mp (W.add_mem (elementary_W c.property) (W.smul_mem q ht)))

end MathLab.ClosedTuples

