module

public import MathLab.CycleElementary

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


/-- Two measurements of the same (possibly infinite-dimensional) space give
the same image and kernel if the second factors through the first and misses
none of the first measurement's answers. Finite output dimension is essential. -/
theorem equal_readings {E V : Type} [AddCommGroup E] [AddCommGroup V]
    [Module ℂ E] [Module ℂ V] [FiniteDimensional ℂ V]
    (p q : E →ₗ[ℂ] V) (hk : p.ker ≤ q.ker) (hi : p.range ≤ q.range) :
    p.range = q.range ∧ p.ker = q.ker := by
  obtain ⟨j,hj⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  let r := q.comp j
  have he (v : E) : r (p.rangeRestrict v) = q v := by
    have hu : p (j (p.rangeRestrict v)) = p v :=
      congrArg Subtype.val (LinearMap.congr_fun hj (p.rangeRestrict v))
    have ht : j (p.rangeRestrict v) - v ∈ p.ker := by
      rw [LinearMap.mem_ker, map_sub, hu, sub_self]
    have hv := LinearMap.mem_ker.mp (hk ht)
    rw [map_sub] at hv
    exact sub_eq_zero.mp hv
  have hr : r.range = q.range := by
    apply le_antisymm (LinearMap.range_comp_le_range _ _)
    rintro _ ⟨v,rfl⟩
    exact ⟨p.rangeRestrict v, he v⟩
  have hdim := r.finrank_range_add_finrank_ker
  rw [hr] at hdim
  have hd := Submodule.finrank_mono hi
  refine ⟨Submodule.eq_of_le_of_finrank_le hi (by omega), le_antisymm hk ?_⟩
  have hz : r.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro v hv
  have ht : p.rangeRestrict v ∈ r.ker := by
    rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp hv]
  rw [hz, Submodule.mem_bot] at ht
  exact LinearMap.mem_ker.mpr (congrArg Subtype.val ht)

/-- Extend arbitrary assigned values on independent vectors by linearity. -/
theorem assign {ι E : Type} [AddCommGroup E] [Module ℚ E] {z : ι → E}
    (h : LinearIndependent ℚ z) (v : ι → ℂ) : ∃ f : E →ₗ[ℚ] ℂ, ∀ i, f (z i) = v i := by
  let u := (Finsupp.linearCombination ℚ v).comp h.repr
  obtain ⟨f,hf⟩ := u.exists_extend
  refine ⟨f, fun i => ?_⟩
  let a : Submodule.span ℚ (Set.range z) :=
    ⟨z i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine (LinearMap.congr_fun hf a).trans ?_
  unfold u
  rw [LinearMap.comp_apply, h.repr_eq_single i a rfl, Finsupp.linearCombination_single, one_smul]

end MathLab.ClosedTuples

