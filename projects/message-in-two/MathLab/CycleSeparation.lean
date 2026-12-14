module

public import MathLab.CycleEigen

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

variable {x y a b : ℂ}

/-- The slope must itself vary. Otherwise exp(x) would be a nonzero
eigenvector with constant nonzero eigenvalue, contradicting algebraicity in x. -/
theorem Slope.moves (h : Slope x a) (hx : Coupled x) (hd : Discrepancy) :
    ∃ d : Delta, d a ≠ 0 := by
  obtain ⟨e, he⟩ := hx.moving hd
  let d := (e x)⁻¹ • e
  have ht : d x = 1 := by unfold d; rw [ Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ he]
  have hu : d (exp x) = a * exp x := by rw [h, ht, mul_one]
  exact ⟨d, fun hh => eigen_transcendental ht hu hh (h.nonzero hx hd) (exp_ne_zero x) hx.forward⟩

/-- Apply the slope equation to the commutator of two derivations.
The second derivatives cancel and only a two-by-two determinant remains. -/
theorem Slope.bracket (h : Slope x a) (d e : Delta) : d a * e x = e a * d x := by
  have hb := h ⁅d,e⁆
  simp only [Derivation.commutator_apply, h d, h e, d.leibniz, e.leibniz, smul_eq_mul] at hb
  apply mul_right_cancel₀ (exp_ne_zero x)
  linear_combination hb

/-- A rational linear functional separates one input from the line of another.
The discrepancy theorem turns that separation into a field derivation. -/
theorem separates (hd : Discrepancy) (hx : Slope x a) (hy : Slope y b) (h : Coupled y)
    (ht : x ∉ Submodule.span ℚ ({y} : Set ℂ)) : ∃ d : Delta, d x ≠ 0 ∧ d y = 0 := by
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem ht
  have fy : f y = 0 := hk (Submodule.subset_span (Set.mem_singleton y))
  let g := (algebraMap ℚ ℂ).toAddMonoidHom.comp f.toAddMonoidHom
  obtain ⟨d, hv⟩ := hd g
  change ∀ z, d z - rate d z = algebraMap ℚ ℂ (f z) at hv
  refine ⟨d, ?_, ?_⟩
  · intro he
    have hu := hv x
    rw [hx.rate_eq, he, mul_zero, sub_self] at hu
    exact hf ((map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp hu.symm)
  · have hu := hv y
    rw [hy.rate_eq, fy, map_zero, ← one_sub_mul] at hu
    exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr (hy.ne_one h hd).symm)

/-- Equal slopes force the inputs to lie on the same rational line. -/
theorem Slope.distinct (hx : Slope x a) (hy : Slope y b) (cx : Coupled x) (cy : Coupled y)
    (hd : Discrepancy) (ht : x ∉ Submodule.span ℚ ({y} : Set ℂ)) : a ≠ b := by
  rintro rfl
  obtain ⟨e, he, hz⟩ := separates hd hx hy cy ht
  obtain ⟨f, hf⟩ := cy.moving hd
  obtain ⟨d, hd'⟩ := hx.moves cx hd
  have h := hy.bracket e f
  rw [hz, mul_zero] at h
  have h0 := (mul_eq_zero.mp h).resolve_right hf
  have h' := hx.bracket d e
  rw [h0, zero_mul] at h'
  exact mul_ne_zero hd' he h'

end MathLab.ExpCycle

