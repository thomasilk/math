module

public import MathLab.CycleDerivative

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

variable {ι : Type} {z : ι → ℂ} {s : ι → ι}

/-- The vectors of all possible values of a derivation on a tuple. -/
def values (z : ι → ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {u | ∃ d : Delta, ∀ i, d (z i) = u i}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨d,h⟩ ⟨e,g⟩
    exact ⟨d + e, fun i => by rw [Derivation.add_apply, h, g, Pi.add_apply]⟩
  smul_mem' := by
    rintro a u ⟨d,h⟩
    exact ⟨a • d, fun i => by rw [Derivation.smul_apply, h, Pi.smul_apply]⟩

/-- On a closed diagram the exponential discrepancy is a matrix on the tuple. -/
def update (z : ι → ℂ) (s : ι → ι) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun v i := v i - v (s i) / z (s i)
  map_add' v w := by ext i; simp only [Pi.add_apply, add_div]; ring
  map_smul' c v := by ext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem update_apply (u : ι → ℂ) (i : ι) :
    update z s u i = u i - u (s i) / z (s i) := rfl

theorem update_deriv (hs : ∀ i, Step (z i) (z (s i))) (d : Delta) (i : ι) :
    update z s (d ∘ z) i = d (z i) - d (exp (z i)) / exp (z i) := by
  simp only [update_apply, Function.comp_apply]
  rw [← (hs i).rate_eq]
  rfl

theorem trace_map (hd : Discrepancy) (hs : ∀ i, Step (z i) (z (s i))) (f : ℂ →+ ℂ) :
    f ∘ z ∈ (values z).map (update z s) := by
  obtain ⟨d, h⟩ := hd f
  refine ⟨d ∘ z, ⟨d, fun _ => rfl⟩, ?_⟩
  exact funext fun i => (update_deriv hs d i).trans (h (z i))

variable [Finite ι]

theorem closed (hd : Discrepancy) (hs : ∀ i, Step (z i) (z (s i))) :
    values z = (values z).map (update z s) := by
  apply Submodule.eq_of_le_of_finrank_le _ (Submodule.finrank_map_le _ _)
  rintro v ⟨d, h⟩
  have he : v = d.toLinearMap.toAddMonoidHom ∘ z := funext fun i => (h i).symm
  rw [he]
  exact trace_map hd hs _

/-- Every additive assignment on the tuple can be matched by a derivation. -/
theorem match_additive (hd : Discrepancy) (hs : ∀ i, Step (z i) (z (s i))) (f : ℂ →+ ℂ) :
    f ∘ z ∈ values z := (closed hd hs).symm ▸ trace_map hd hs f

/-- An immediate but useful consequence of matching the identity assignment. -/
theorem translate (hd : Discrepancy) (hs : ∀ i, Step (z i) (z (s i))) :
    ∃ d : Delta, ∀ i, d (z i) = 1 := by
  obtain ⟨e, he⟩ := match_additive hd hs (AddMonoidHom.id ℂ)
  obtain ⟨d, hh⟩ := match_additive hd hs (rate e)
  refine ⟨d, fun i => ?_⟩
  rw [hh, Function.comp_apply, (hs i).rate_eq, he]
  exact div_self (hs i).ne

end MathLab.ExpCycle

