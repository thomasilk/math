import MathLab.FrameEquality
import MathLab.FrameRatio

/-! The numerical bounds are realized by unitary representations. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical

/-- A genuine group example that defeats budget factor C at loss
coefficient K. Here N = b², the projection is the identity, and all
of the source is allowed. -/
def Counter (N : ℕ) (C K : ℝ) : Prop :=
  ∃ (G S T : Type) (_ : Group G) (_ : Fintype G)
    (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (_ : FiniteDimensional ℂ S)
    (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℂ T) (_ : FiniteDimensional ℂ T)
    (ρ : G →* Module.End ℂ T) (B : S →ₗ[ℂ] T),
    (∀ (s : G) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    0 < (finrank ℂ T : ℝ) ∧ 0 < (finrank ℂ S : ℝ) ∧
    LowerOnRestrictions B (8*(N:ℝ))⁻¹ ∧
    (finrank ℂ T : ℝ) * (∑ s : G, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) =
      (Fintype.card G : ℝ)*((1+(8*(N:ℝ))⁻¹)*(finrank ℂ S : ℝ)^2) ∧
    ∀ L : Finset G,
      (L.card : ℝ)*finrank ℂ S ≤ C * finrank ℂ T * Real.log (1+2*(N:ℝ)) →
      (finrank ℂ ↥(⨆ i ∈ L, LinearMap.range (ρ i ∘ₗ B)) : ℝ) <
        (1 - K/N) * finrank ℂ T

theorem realize {G : Type} [Group G] [Fintype G]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {N : ℕ} (hn : 4 ≤ N) (hg : Fintype.card G = N^4)
    (V : OrthonormalBasis (Index G (N^3) (copies N) (idle N)) ℂ E)
    {C K : ℝ} (hb : ∀ t : ℕ, t * active N / N ≤ C * Real.log (1+2*(N:ℝ)) →
      K < N * (1-active N + active N *
        (((N^4-t).choose (N^3) : ℝ) / ((N^4).choose (N^3) : ℝ)))) :
    Counter N C K := by
  have hd : finrank ℂ E = total N := by
    rw [finrank_eq_card_basis V.toBasis, size_index, hg, total]
  have hr := total_rank V
  rw [hg, Nat.cast_pow, Nat.cast_pow] at hr
  have hs : (finrank ℂ (src V) : ℝ) = active N / N * total N := small_input hn hr
  have hp : (4:ℝ) ≤ N := by exact_mod_cast hn
  have hx : 0 < (N:ℝ) := by linarith
  have ha : 0 < active N := lt_of_lt_of_le (by field_simp; linarith) (active_lower hp)
  obtain ⟨hl, hu⟩ := loss_ok hn
  refine ⟨G, src V, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, rep V, B V (loss N), unitary V,
    by rw [hd]; exact total_pos hn, ?_, near_inject _ hl hu, ?_, ?_⟩
  · rw [hs]
    exact mul_pos (div_pos ha hx) (total_pos hn)
  · apply moment_identity V hu
    rw [hd, hg]
    exact loss_formula hn
  · intro L ht
    rw [hd] at ht ⊢
    have hc := hb L.card (price_condition hn hs ht)
    refine severe hn ?_ hc
    have hi := rank_hit V (loss N) L
    rw [hg] at hi
    exact_mod_cast hi

end MathLab.Fill.Stars

