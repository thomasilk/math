module

public import MathLab.CycleEdges

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

variable {ι : Type} {z a v : ι → ℂ} {s : ι → ι}

/-- The logarithmic derivative on a diagram gives a weighted shift. -/
def shift (s : ι → ι) (a : ι → ℂ) : Module.End ℂ (ι → ℂ) where
  toFun w i := a i * w (s i)
  map_add' v w := by ext i; simp only [Pi.add_apply, mul_add]
  map_smul' c w := by ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

theorem shift_apply (w : ι → ℂ) (i : ι) : shift s a w i = a i * w (s i) := rfl

theorem shift_formula (ha : ∀ i, Tangent (z i) (z (s i)) (a i)) (d : Delta) (i : ι) :
    ((LinearMap.id : Module.End ℂ (ι → ℂ)) - shift s a) (d ∘ z) i = d (z i) - d (exp (z i)) / exp (z i) := by
  change d (z i) - a i * d (z (s i)) = d (z i) - rate d (z i)
  rw [(ha i).rate_eq]

/-- Every additive trace on this tuple is realized by a field derivation. -/
def Flexible (z : ι → ℂ) : Prop := ∀ f : ℂ →+ ℂ, f ∘ z ∈ values z

theorem flexible_of_edges [Finite ι] (hd : Discrepancy)
    (he : ∀ i, Edge (z i) (z (s i))) : Flexible z := by
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i => (he i).tangent)
  let A := (LinearMap.id : Module.End ℂ (ι → ℂ)) - shift s a
  have hm : ∀ f : ℂ →+ ℂ, f ∘ z ∈ (values z).map A := by
    intro f
    obtain ⟨d,h⟩ := hd f
    exact ⟨d ∘ z, ⟨d,fun _ => rfl⟩, funext fun i => (shift_formula ha d i).trans (h (z i))⟩
  have hu : values z = (values z).map A := by
    apply Submodule.eq_of_le_of_finrank_le _ (Submodule.finrank_map_le _ _)
    rintro w ⟨d,h⟩
    have hh : w = d.toLinearMap.toAddMonoidHom ∘ z := funext fun i => (h i).symm
    rw [hh]
    exact hm _
  intro f
  rw [hu]
  exact hm f

theorem Flexible.dilate (h : Flexible z) : ∃ d : Delta, ∀ i, d (z i) = z i :=
  h (AddMonoidHom.id ℂ)

theorem Flexible.separate (h : Flexible z) (i j : ι)
    (hn : z i ∉ Submodule.span ℚ ({z j} : Set ℂ)) :
    ∃ d : Delta, d (z i) ≠ 0 ∧ d (z j) = 0 := by
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have hy : f (z j) = 0 := hk (Submodule.subset_span (Set.mem_singleton _))
  let g := (algebraMap ℚ ℂ).toAddMonoidHom.comp f.toAddMonoidHom
  obtain ⟨d, hv⟩ := h g
  change ∀ t, d (z t) = algebraMap ℚ ℂ (f (z t)) at hv
  refine ⟨d, ?_, ?_⟩
  · rw [hv, ne_eq, map_eq_zero_iff _ (algebraMap ℚ ℂ).injective]
    exact hf
  · rw [hv, hy, map_zero]

theorem Flexible.derive (h : Flexible z) (hv : v ∈ values z) (d : Delta) :
    d ∘ v ∈ values z := by
  obtain ⟨e, he⟩ := hv
  have ht : v = e ∘ z := funext fun i => (he i).symm
  rw [ht]
  exact h (d.toLinearMap.toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom)

theorem Flexible.shift_mem (h : Flexible z) (ha : ∀ i, Tangent (z i) (z (s i)) (a i))
    (hv : v ∈ values z) : shift s a v ∈ values z := by
  obtain ⟨d, hd⟩ := hv
  have ht : shift s a v = rate d ∘ z := by
    funext i
    rw [shift_apply, Function.comp_apply, (ha i).rate_eq, hd]
  rw [ht]
  exact h (rate d)

end MathLab.ExpCycle

