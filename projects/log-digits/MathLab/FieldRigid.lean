module

public import MathLab.FieldDuality

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}
  {ι J : Type} {x : ι → ℂ} {z : J → ℂ}

/-- For a partial exponential field with input space M and ambient field K,
the usual exponential rule on M forces a derivation to kill K. -/
structure Rigid (M : Submodule ℚ ℂ) (K : IntermediateField ℚ ℂ) : Prop where
  inside : M ≤ K.toSubmodule
  outputs : ∀ a ∈ M, exp a ∈ K
  kill : ∀ d : Delta, (∀ a ∈ M, d a - d (exp a) / exp a = 0) → ∀ t ∈ K, d t = 0

/-- The field from the finite tuple construction is rigid. -/
theorem rigid_A (hd : Discrepancy) : Rigid W A := by
  refine ⟨fun _ h => W_mem_A h, fun _ h => h, ?_⟩
  intro d h t ht
  let e : fixed := ⟨d,frozen d (fun _ ha => h _ (elementary_W ha))⟩
  obtain ⟨s,hs,hh⟩ := ht
  exact through_base e (hs.lock hd e (fun _ ha => h _ (hs.input_W ha))) hh

namespace Rigid

variable (r : Rigid M K)
include r

theorem prescribe (hd : Discrepancy) (f : ℂ →ₗ[ℚ] ℂ) (hf : ∀ a ∈ M, f a = 0) :
    ∃ d : Delta, (∀ a ∈ K, d a = 0) ∧ (∀ a ∈ K, d (exp a) = -f a * exp a) ∧
      ∀ a, exp a ∈ K → d a = f a := by
  obtain ⟨d,h⟩ := hd f.toAddMonoidHom
  have hk := r.kill d (fun a ha => (h a).trans (hf a ha))
  refine ⟨d,hk,?_,?_⟩
  · intro a ha
    have hh := h a
    rw [hk _ ha,zero_sub] at hh
    exact (div_eq_iff (exp_ne_zero _)).mp (neg_eq_iff_eq_neg.mp hh)
  · intro a ha
    have hh := h a
    rw [hk _ ha,zero_div,sub_zero] at hh
    exact hh

/-- The domain of the partial exponential is determined by the field itself. -/
theorem domain (hd : Discrepancy) (a : ℂ) : a ∈ M ↔ a ∈ K ∧ exp a ∈ K := by
  refine ⟨fun ha => ⟨r.inside ha,r.outputs _ ha⟩,fun ⟨ha,hb⟩ => ?_⟩
  by_contra hn
  obtain ⟨f,hf,h⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨d,hk,_,hl⟩ := r.prescribe hd ((Algebra.linearMap ℚ ℂ).comp f) (by
    intro b hb
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp (h hb), map_zero])
  have he := (hl a hb).symm.trans (hk a ha)
  change (f a : ℂ) = 0 at he
  exact hf (Rat.cast_eq_zero.mp he)

end Rigid

end MathLab.ClosedTuples

