import MathLab.FrameCounts
import MathLab.FrameScaled

/-! Exact second moment for the scaled star inclusion. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
variable {G : Type} [Group G] [Fintype G] {k a d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (V : OrthonormalBasis (Index G k a d) ℂ E)
variable [FiniteDimensional ℂ E]

abbrev src := ↥(coords V (hit {1}))

def B (ε : ℝ) : src V →ₗ[ℂ] E := inject (coords V (hit {1})) ε

theorem translate_out {ε : ℝ} (he : ε ≤ 1) (g : G) :
    (rep V g ∘ₗ B V ε) ∘ₗ (rep V g ∘ₗ B V ε).adjoint =
      (1-ε) • mask V (hit {g}) := by
  rw [adjoint_comp]
  change rep V g * (B V ε ∘ₗ (B V ε).adjoint) * (rep V g).adjoint = _
  rw [B, output _ he, coords_proj, mul_smul_comm, smul_mul_assoc, push_mask,
    adjoint_orbit (unitary V), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem mean_out {ε : ℝ} (he : ε ≤ 1) :
    (average uniform fun g => (rep V g ∘ₗ B V ε) ∘ₗ (rep V g ∘ₗ B V ε).adjoint) =
       ((Fintype.card G : ℝ)⁻¹ * (1-ε) * k) • mask V live := by
  simp only [average, uniform, translate_out V he, ← Finset.smul_sum, sum_masks, smul_smul,
    mul_assoc]

theorem second_moment {ε : ℝ} (he : ε ≤ 1) :
    (Fintype.card G : ℝ)⁻¹ * (∑ g : G, mass ((B V ε).adjoint ∘ₗ rep V g ∘ₗ B V ε)) =
      ((Fintype.card G : ℝ)⁻¹ * (1-ε) * k)^2 * ((Fintype.card G).choose k * a : ℕ) := by
  rw [← orbit_average (unitary V) (B V ε), mean_out V he, sq, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← coords_proj V, proj_sq, coords_proj, tr_smul,
    mask_trace, size_live, sq]

theorem moment_identity {ε : ℝ} (he : ε ≤ 1) (D : ℝ)
    (hD : D * (1-ε)^2 = (1+ε) * ((Fintype.card G).choose k * a : ℕ)) :
    D * (∑ g : G, mass ((B V ε).adjoint ∘ₗ rep V g ∘ₗ B V ε)) =
      (Fintype.card G : ℝ) * ((1+ε) * (finrank ℂ (src V) : ℝ)^2) := by
  have hm : 0 < (Fintype.card G : ℝ) := by positivity
  have hb : (finrank ℂ (src V) : ℝ) =
      k * (((Fintype.card G).choose k * a : ℕ) : ℝ) / Fintype.card G := by
    rw [eq_div_iff hm.ne', mul_comm]
    exact total_rank V
  rw [hb]
  have hi := second_moment V he
  rw [← div_eq_inv_mul, div_eq_iff hm.ne'] at hi
  rw [hi]
  calc
    _ = D*(1-ε)^2 * (k:ℝ)^2 * ((Fintype.card G).choose k * a : ℕ) / Fintype.card G := by
      field_simp
    _ = _ := by rw [hD]; field_simp

theorem rank_hit (ε : ℝ) (L : Finset G) :
    finrank ℂ ↥(⨆ i ∈ L, LinearMap.range (rep V i ∘ₗ B V ε)) +
      (Fintype.card G - L.card).choose k * a ≤ (Fintype.card G).choose k * a := by
  have hs : (⨆ i ∈ L, LinearMap.range (rep V i ∘ₗ B V ε)) ≤ coords V (hit L) := by
    apply iSup₂_le
    intro g hg
    rw [LinearMap.range_comp]
    exact (Submodule.map_mono (inject_range _ _)).trans
      ((moving_le V g).trans (coords_mono V (star_subset hg)))
  have hi := Submodule.finrank_mono hs
  rw [coords_rank] at hi
  exact (Nat.add_le_add_right hi _).trans_eq (size_hit L)

end MathLab.Fill.Stars

