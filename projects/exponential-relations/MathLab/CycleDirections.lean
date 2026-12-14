module

public import MathLab.CycleIsolation

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- Forget nonzero rational factors. -/
def direction (x : ℂ) : Submodule ℚ ℂ := Submodule.span ℚ {x}

variable {x y w : ℂ} {ι : Type} {z : ι → ℂ}

theorem mem_direction (x : ℂ) : x ∈ direction x := Submodule.mem_span_singleton_self _

theorem direction_eq (hx : x ≠ 0) (h : x ∈ direction y) : direction x = direction y := by
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
  have hn : q ≠ 0 := fun h' => hx (by rw [← hq, h', zero_smul])
  apply le_antisymm
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr h
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
    exact Submodule.mem_span_singleton.mpr ⟨q⁻¹, by rw [← hq,inv_smul_smul₀ hn]⟩

theorem vanish_on_line (f : ℂ →+ ℂ) (h : direction x = direction y)
    (hy : f y = 0) : f x = 0 := by
  have hx : x ∈ direction y := h ▸ mem_direction x
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hx
  rw [← hq, map_rat_smul, hy, smul_zero]

theorem alg_le (h : x ∈ direction y) : alg x ≤ alg y := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
  rw [← hq]
  exact (alg y).toSubmodule.smul_mem q (Algebra.subset_adjoin (Set.mem_singleton _))

/-- The target can be replaced by any other representative of its rational line. -/
theorem Edge.replace (h : Edge x y) (hn : w ≠ 0) (hw : direction w = direction y) :
    Edge x w := by
  have hm : w ∈ direction y := hw ▸ mem_direction w
  have hp : y ∈ direction w := hw.symm ▸ mem_direction y
  refine ⟨h.source,hn,?_,?_⟩
  · exact h.forward.tower_top_of_subalgebra_le (alg_le hp)
  · obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hm
    rw [← hq,Algebra.smul_def]
    rw [IsScalarTower.algebraMap_apply ℚ (alg (exp x)) ℂ]
    exact (isAlgebraic_algebraMap _).mul h.backward

theorem DifferentLines.inj (h : DifferentLines z) : Function.Injective (direction ∘ z) := by
  intro i j h'
  by_contra hn
  apply h i j hn
  change z i ∈ direction (z j)
  change direction (z i) = direction (z j) at h'
  rw [← h']
  exact mem_direction _

/-- An incoming source line determines at most one possible target line
in a tuple whose additive assignments can all be realized. -/
theorem Flexible.determined (h : Flexible z) (i j : ι) (he : Edge x (z i)) (hf : Edge y (z j))
    (hs : direction x = direction y) : direction (z i) = direction (z j) := by
  apply direction_eq he.target
  by_contra hn
  obtain ⟨d, hi, hj⟩ := h.separate i j hn
  exact hi ((he.vanish d).mp (vanish_on_line _ hs ((hf.vanish d).mpr hj)))

end MathLab.ExpCycle

