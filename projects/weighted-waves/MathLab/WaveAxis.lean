module

public import MathLab.WaveTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod

/-! Orthogonal coordinates in which the first coordinate points along the frequency.
Even the zero frequency is allowed in this change of variables. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Submodule MeasureTheory

abbrev Cross (m : ℕ) := EuclideanSpace ℝ (Fin (2*m))
abbrev Full (m : ℕ) := WithLp 2 (ℝ × Cross m)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}

theorem axis_norm (s : ℝ) (y : Cross m) :
    ‖WithLp.toLp 2 (s,y)‖^2 = s^2 + ‖y‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖s‖^2 + ‖y‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

theorem rotate (hd : Module.finrank ℝ E = 2*m+1) (w : E) :
    ∃ U : Full m ≃ₗᵢ[ℝ] E, U (WithLp.toLp 2 (‖w‖,0)) = w := by
  have he : Module.finrank ℝ (Full m) = Module.finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Cross m)).finrank_eq,Module.finrank_prod,
      Module.finrank_self,hd,finrank_euclideanSpace_fin,add_comm]
  let V := (stdOrthonormalBasis ℝ (Full m)).equiv (stdOrthonormalBasis ℝ E) (finCongr he)
  let a := WithLp.toLp 2 (‖w‖,(0:Cross m))
  have hn : ‖V a‖ = ‖w‖ := by
    rw [V.norm_map,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),axis_norm]
    simp
  exact ⟨V.trans (reflection (ℝ ∙ (V a - w))ᗮ),reflection_sub hn⟩

omit [FiniteDimensional ℝ E] in
theorem axis_inner (w : E) (U : Full m ≃ₗᵢ[ℝ] E)
    (hu : U (WithLp.toLp 2 (‖w‖,0)) = w) (s : ℝ) (y : Cross m) :
    inner ℝ w (U (WithLp.toLp 2 (s,y))) = ‖w‖ * s := by
  conv_lhs => lhs; rw [← hu]
  rw [U.inner_map_map,WithLp.prod_inner_apply]
  change inner ℝ ‖w‖ s + inner ℝ (0:Cross m) y = _
  rw [Real.inner_apply,inner_zero_left,add_zero]

variable [MeasurableSpace E] [BorelSpace E]

theorem sliced (U : Full m ≃ₗᵢ[ℝ] E) (g : E → ℂ) (hg : Integrable g) :
    (∫ t, g t) = ∫ s : ℝ, ∫ y : Cross m, g (U (WithLp.toLp 2 (s,y))) := by
  let V := (MeasurableEquiv.toLp 2 (ℝ × Cross m)).trans U.toMeasurableEquiv
  have hp : MeasurePreserving V volume volume :=
    U.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Cross m))
  rw [← hp.integral_comp' g]
  exact integral_prod (g ∘ V) ((hp.integrable_comp hg.aestronglyMeasurable).mpr hg)

end MathLab.Waves

