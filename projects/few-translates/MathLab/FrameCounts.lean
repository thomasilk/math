import MathLab.FrameRep

/-! The sum of the star projections is k times the projection onto
the live coordinates. Each label occurs equally often. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
variable {G : Type} [Group G] [Fintype G] {k a d : ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (V : OrthonormalBasis (Index G k a d) ℂ E)

omit [Group G] in
theorem sum_masks :
    (∑ g : G, mask V (hit {g})) = (k:ℝ) • mask V live := by
  apply V.toBasis.ext
  intro i
  change (∑ g : G, mask V (hit {g})) (V i) = ((k:ℝ) • mask V live) (V i)
  rw [LinearMap.sum_apply, LinearMap.smul_apply, mask_apply]
  rcases i with i|i
  · rw [ite_eq_left (left_live _)]
    simp only [mask_apply, in_star, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, size_choice, Nat.cast_smul_eq_nsmul]
  · simp [mask_apply, right_miss, right_dead]

theorem same_trace (g : G) : tr (mask V (hit {g})) = tr (mask V (hit {1})) := by
  have he : rep V g⁻¹ * rep V g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hi : rep V g * rep V g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc
    _ = tr (mask V (hit {g}) * rep V g * rep V g⁻¹) := by rw [mul_assoc, hi, mul_one]
    _ = _ := by rw [← push_mask, tr_cycle, he, one_mul]

theorem total_rank [FiniteDimensional ℂ E] :
    (Fintype.card G : ℝ) * finrank ℂ ↥(coords V (hit {1})) =
      (k:ℝ) * ((Fintype.card G).choose k * a : ℕ) := by
  have he := congrArg tr (sum_masks V)
  rw [tr_sum, tr_smul, mask_trace, size_live] at he
  simp only [same_trace V, sum_const, card_univ, nsmul_eq_mul] at he
  rw [mask_trace, ← coords_rank V] at he
  exact he

theorem moving_le (g : G) : (coords V (hit {1})).map (rep V g) ≤ coords V (hit {g}) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨rep V g x, (DFunLike.congr_fun (push_mask V g) x).symm⟩

end MathLab.Fill.Stars

