import MathLab.FrameTwoMoves
import MathLab.FrameIntersect

/-! The full second moment sees both blocks, even when only one can be used. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
namespace Two

variable {G : Type} [Group G] [Fintype G] {k l x y d : ℕ}
local notation "I" => Points G k l x y d
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (V : OrthonormalBasis (Points G k l x y d) ℂ E)

omit [FiniteDimensional ℂ E] [Group G] in
theorem sum_views :
    (∑ g : G, mask V (selected g)) = (k:ℝ) • mask V first + (l:ℝ) • mask V second := by
  apply V.toBasis.ext
  intro i
  change (∑ g : G, mask V (selected g)) (V i) =
    ((k:ℝ) • mask V first + (l:ℝ) • mask V second) (V i)
  rw [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  rcases i with (i|i)|(i|i)
  · simp only [mask_apply, selected, first, second, inl_mem_disjSum, in_star, left_live,
      notMem_empty, ite_true, ite_false, smul_zero, add_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,size_choice,
      Nat.cast_smul_eq_nsmul]
  · simp [mask_apply, selected, first, second, right_miss, right_dead]
  · simp only [mask_apply, selected, first, second, inr_mem_disjSum, in_star, left_live,
      notMem_empty, ite_true, ite_false, smul_zero, zero_add, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,size_choice,
      Nat.cast_smul_eq_nsmul]
  · simp [mask_apply, selected, first, second, right_miss, right_dead]

abbrev T := ↥(coords V source)

def inputMap : T V →ₗ[ℂ] E := partialMap (coords V source) (coords V (selected 1))

def usable : Submodule ℂ (T V) := (coords V allowed).comap (coords V source).subtype

theorem image_eq :
    inputMap V ∘ₗ (inputMap V).adjoint = mask V (selected 1) :=
  (partial_output (coords_mono V sub_source)).trans (coords_proj V _)

theorem translated (g : G) :
    (rho V g ∘ₗ inputMap V) ∘ₗ (rho V g ∘ₗ inputMap V).adjoint = mask V (selected g) := by
  rw [adjoint_comp]
  change rho V g * (inputMap V ∘ₗ (inputMap V).adjoint) * (rho V g).adjoint = _
  rw [image_eq, move_mask V g (move_selected g), adjoint_orbit (isometry V),
    mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem mean_views :
    (average uniform fun g => (rho V g ∘ₗ inputMap V) ∘ₗ (rho V g ∘ₗ inputMap V).adjoint) =
       ((k:ℝ)/Fintype.card G) • mask V first + ((l:ℝ)/Fintype.card G) • mask V second := by
  simp only [average, uniform, translated, ← Finset.smul_sum, sum_views, smul_add, smul_smul,
    div_eq_inv_mul]

theorem moment :
    (Fintype.card G : ℝ)⁻¹ *
      (∑ g : G, mass ((inputMap V).adjoint ∘ₗ rho V g ∘ₗ inputMap V)) =
      ((k:ℝ)/Fintype.card G)^2 * ((Fintype.card G).choose k * x : ℕ) +
      ((l:ℝ)/Fintype.card G)^2 * ((Fintype.card G).choose l * y : ℕ) := by
  have hd : Disjoint (first : Finset I) second := by
    apply disjoint_left.mpr
    rintro (i|i) <;> simp [first, second]
  rw [← orbit_average (isometry V),mean_views,squared_mix V hd,first,second,
    card_disjSum,card_disjSum,card_empty,card_empty,add_zero,zero_add,size_live,size_live]

end Two

end MathLab.Fill.Stars
