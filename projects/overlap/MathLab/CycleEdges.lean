module

public import MathLab.CycleLines

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- A nonzero source and target. The pair (exp x, y) lies on an
algebraic correspondence, with neither coordinate free over the other. -/
structure Edge (x y : ℂ) : Prop where
  source : x ≠ 0
  target : y ≠ 0
  forward : IsAlgebraic (alg y) (exp x)
  backward : IsAlgebraic (alg (exp x)) y

/-- A logarithmic derivative with respect to the target coordinate. -/
structure Tangent (x y a : ℂ) : Prop where
  nz : a ≠ 0
  formula : ∀ d : Delta, d (exp x) = a * d y * exp x

variable {x y a : ℂ}

theorem Edge.vanish (h : Edge x y) (d : Delta) : rate d x = 0 ↔ d y = 0 := by
  change d (exp x) / exp x = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (exp_ne_zero _)]
  exact ⟨through_relation d h.backward, through_relation d h.forward⟩

theorem Edge.tangent (h : Edge x y) : ∃ a : ℂ, Tangent x y a := by
  by_cases hm : ∃ d : Delta, d y ≠ 0
  · obtain ⟨e, he⟩ := hm
    have hu : e (exp x) ≠ 0 := fun h' => he (through_relation e h.backward h')
    refine ⟨e (exp x) / (e y * exp x), div_ne_zero hu (mul_ne_zero he (exp_ne_zero _)), ?_⟩
    intro d
    have hh := through_relation ((e y) • d - (d y) • e) h.forward (by
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, sub_eq_zero, mul_comm])
    simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, sub_eq_zero] at hh
    have := exp_ne_zero x
    field_simp
    linear_combination hh
  · push Not at hm
    exact ⟨1, one_ne_zero, fun d => by
      rw [through_relation d h.forward (hm d), hm, mul_zero, zero_mul]⟩

theorem Tangent.rate_eq (h : Tangent x y a) (d : Delta) : rate d x = a * d y := by
  change d (exp x) / exp x = _
  rw [h.formula, mul_div_cancel_right₀ _ (exp_ne_zero x)]

theorem Tangent.bracket (h : Tangent x y a) (d e : Delta) : d a * e y = e a * d y := by
  have hb := h.formula ⁅d,e⁆
  simp only [Derivation.commutator_apply, h.formula d, h.formula e, d.leibniz, e.leibniz,
    smul_eq_mul] at hb
  apply mul_right_cancel₀ (exp_ne_zero x)
  linear_combination hb

/-- As soon as y varies, the slope must vary with it. -/
theorem Tangent.moves (h : Tangent x y a) (he : Edge x y) (d : Delta) (hy : d y ≠ 0) :
    d a ≠ 0 := by
  let e := (d y)⁻¹ • d
  have ht : e y = 1 := by unfold e; rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy]
  have hu : e (exp x) = a * exp x := by rw [h.formula, ht, mul_one]
  intro hh
  have ha : e a = 0 := by unfold e; rw [Derivation.smul_apply, hh, smul_zero]
  exact eigen_transcendental ht hu ha h.nz (exp_ne_zero x) he.forward

theorem Tangent.still (h : Tangent x y a) (e : Delta) (hy : e y ≠ 0)
    (d : Delta) (hz : d y = 0) : d a = 0 := by
  have hd := h.bracket d e
  rw [hz, mul_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_right hy

end MathLab.ExpCycle

