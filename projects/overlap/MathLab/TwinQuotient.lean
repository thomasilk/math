module

public import MathLab.TwinBranchTest

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


namespace Branch

theorem zero_test (hd : Discrepancy) (w : Weight) (h : w none = 0) :
    decode w ∈ Numbers ↔ w = 0 := by
  constructor
  · intro hw
    let c : Numbers := ⟨_,hw⟩
    have hc : decode (Finsupp.single none c) = decode w := by
      rw [decode,Finsupp.linearCombination_single,Function.comp_apply,key,exp_zero]
      exact mul_one _
    have he := decode_injective hd hc
    have hz : c = 0 := by simpa only [Finsupp.single_eq_same,h] using DFunLike.congr_fun he none
    rw [← he,hz,Finsupp.single_zero]
  · rintro rfl
    rw [map_zero]
    exact zero_mem _

/-- Common algebraic offsets do not contribute in the quotient. -/
theorem ignore_offsets (hd : Discrepancy) (w : I → Weight) (hw : ∀ i, w i none = 0)
    (b : I → Numbers) :
    IndependentMod Numbers.toSubmodule (fun i => decode (w i) + (b i : ℂ)) ↔
    LinearIndependent ℚ w := by
  rw [independentMod_iff,← LinearIndependent.iff_fractionRing ℤ ℚ,linearIndependent_iff']
  have he (T : Finset I) (m : I → ℤ) :
      (∑ i ∈ T, m i • (decode (w i) + (b i : ℂ))) ∈ Numbers.toSubmodule ↔
      ∑ i ∈ T, m i • w i = 0 := by
    have hh : (∑ i ∈ T, m i • w i) none = 0 := by
      simp [Finsupp.finsetSum_apply,hw]
    have hm := integer_sum (T := Numbers.toSubmodule) (u := fun i => (b i : ℂ))
      (fun i => (b i).property) T m
    rw [← zero_test hd _ hh,map_sum]
    simp only [smul_add,Finset.sum_add_distrib,map_zsmul]
    constructor
    · intro h
      simpa only [add_sub_cancel_right] using Numbers.sub_mem h hm
    · intro h
      exact Numbers.add_mem h hm
  simp_rw [he]

theorem value_mod (hd : Discrepancy) (p : I → Branch) (a : I → Numbersˣ) (b : I → Numbers) :
    IndependentMod Numbers.toSubmodule (fun i => value (.step (p i) (a i) (b i))) ↔
      LinearIndependent ℚ (fun i => restricted (p i) (a i)) := by
  have he (i : I) : value (.step (p i) (a i) (b i)) =
      decode (restricted (p i) (a i)) + (b i : ℂ) := by
    rw [decode,restricted,Finsupp.linearCombination_single,Function.comp_apply,key]
    rfl
  simp_rw [he]
  exact ignore_offsets hd _ (by intro i; simp [restricted]) b

end Branch

end MathLab.Towers

