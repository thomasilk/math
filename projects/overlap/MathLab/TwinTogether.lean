module

public import MathLab.TwinSeparation

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


theorem integer_sum {T : Submodule ℚ ℂ} (h : ∀ i, u i ∈ T)
    (S : Finset I) (m : I → ℤ) : (∑ i ∈ S, m i • u i) ∈ T := by
  apply sum_mem
  intro i _
  rw [← Int.cast_smul_eq_zsmul ℚ]
  exact T.smul_mem _ (h i)

/-- Any rational combination of logarithms returning to K already
lies in M. -/
theorem lower_inputs (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (h : ∀ i, exp (u i) ∈ down K) :
    IndependentMod K.toSubmodule u ↔ IndependentMod M u := by
  rw [independentMod_iff,independentMod_iff]
  refine ⟨fun hi T m hm => hi T m (r.inside hm), fun hi T m hm => ?_⟩
  apply hi T m
  exact (crossing r hd hk _).mp ⟨le_up K hm,(down_rigid r hk).outputs _
    (integer_sum (fun i => input_of (h i)) T m)⟩

/-- Relative form for two unbounded towers. No additional mixed
conditions between the two lists are needed. -/
theorem together (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (hu : ∀ i, u i ∈ up K) (hv : ∀ j, exp (v j) ∈ down K) :
    AlgebraicIndependent K (Sum.elim (exp ∘ u) v) ↔
      IndependentMod M u ∧ IndependentMod M v := by
  rw [← lower_inputs r hd hk hv,← pure_log r hd hk hv]
  constructor
  · intro hi
    exact ⟨(pure_exp r hd hu).mp (hi.comp Sum.inl Sum.inl_injective),
      hi.comp Sum.inr Sum.inr_injective⟩
  · rintro ⟨he,hl⟩
    exact stack (le_down K) (fun j => down_closed (hv j)) hl
      ((exp_over_logs r hd hk hu).mpr he)

theorem no_shift : IndependentMod ⊥ u ↔ LinearIndependent ℚ u := by
  rw [independentMod_iff,← LinearIndependent.iff_fractionRing ℤ ℚ,linearIndependent_iff']
  rfl

/-- At the algebraic base only ordinary rational independence remains. -/
theorem two_towers (hd : Discrepancy)
    (hu : ∀ i, u i ∈ up Numbers) (hv : ∀ j, exp (v j) ∈ down Numbers) :
    AlgebraicIndependent Numbers (Sum.elim (exp ∘ u) v) ↔
      LinearIndependent ℚ u ∧ LinearIndependent ℚ v := by
  rw [together numbers_rigid hd numbers_full hu hv,no_shift,no_shift]

end MathLab.Towers

