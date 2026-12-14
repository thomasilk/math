import MathLab.FrameBalance

/-! Clip only after cutting down the source, but keep the second moment
of the full operator. This compares the two averages without guessing
any of their eigenspaces. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

theorem restrict_below (C : S →ₗ[ℂ] E) (R : Submodule ℂ S) :
    ((C ∘ₗ C.adjoint) - (C ∘ₗ proj R) ∘ₗ (C ∘ₗ proj R).adjoint).IsPositive := by
  have h := (compl_pos R).conj_adjoint C
  rw [sub_comp, comp_sub] at h
  rw [adjoint_comp, proj_adj]
  change ((C ∘ₗ C.adjoint) - C ∘ₗ (proj R * proj R) ∘ₗ C.adjoint).IsPositive
  rw [proj_sq]
  exact h

theorem full_mass {C : S →ₗ[ℂ] E} {a : ℝ} (hl : LowerOnRestrictions C (1-a)) :
    a * (finrank ℂ S : ℝ) ≤ mass C := by
  have h := (hl ⊤).trans (mass_restrict C _)
  rw [finrank_top] at h
  linarith only [h]

theorem retained {C : S →ₗ[ℂ] E} {a c : ℝ} (hl : LowerOnRestrictions C (1-a))
    (R : Submodule ℂ S) (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S) :
    ∃ (X : Op), X.IsPositive ∧ (1-X).IsPositive ∧ ((C ∘ₗ C.adjoint)-X).IsPositive ∧
      LinearMap.range X ≤ R.map C ∧ c * finrank ℂ S ≤ tr X := by
  obtain ⟨X,hx,hy,hz,hk,ht⟩ := clip_map (restrict_lower hl R hR)
  have he := (restrict_below C R).add hz
  rw [sub_add_sub_cancel] at he
  rw [coimage] at hk
  exact ⟨X,hx,hy,he,hk,by linarith only [ht]⟩

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

omit [FiniteDimensional ℂ E] in
theorem mean_lower {M : ι → Op} {n : ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : ∀ i, n ≤ tr (M i)) : n ≤ tr (average p M) := by
  rw [average,tr_sum]
  calc
    _ = ∑ i, p i * n := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [tr_smul]
      exact mul_le_mul_of_nonneg_left (hx i) (hp i)

theorem mean_support {M : ι → Op} (W : Submodule ℂ E) (hm : ∀ i, LinearMap.range (M i) ≤ W) :
    proj W * average p M = average p M := by
  have hh (i : ι) : proj W * M i = M i := by
    apply LinearMap.ext
    intro x
    exact W.starProjection_eq_self_iff.mpr (hm i ⟨x, rfl⟩)
  simp only [average, Finset.mul_sum, mul_smul_comm, hh]

end MathLab.Fill
