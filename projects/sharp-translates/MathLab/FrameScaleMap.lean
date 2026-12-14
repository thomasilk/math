import MathLab.FramePartial

/-! Uniform rescaling preserves the rank of every attainable range while
changing the first and second moment at different rates. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

theorem scale_adj (B : S →ₗ[ℂ] E) (x : ℝ) :
    (x • B).adjoint = x • B.adjoint := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smulₛₗ,
    RCLike.real_smul_eq_coe_smul (K := ℂ), starRingEnd_apply,
    RCLike.star_def,RCLike.conj_ofReal]

theorem scale_mass (B : S →ₗ[ℂ] E) (x : ℝ) : mass (x • B) = x^2 * mass B := by
  rw [mass,scale_adj,LinearMap.smul_comp,LinearMap.comp_smul,smul_smul,tr_smul,sq,mass]

theorem scale_overlap (B : S →ₗ[ℂ] E) (A : Op) (x : ℝ) :
    mass ((x • B).adjoint ∘ₗ A ∘ₗ (x • B)) =
      (x^2)^2 * mass (B.adjoint ∘ₗ A ∘ₗ B) := by
  rw [scale_adj,LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.comp_smul,
    smul_smul,scale_mass,sq x]

theorem scale_lower {a b x : ℝ} {C : S →ₗ[ℂ] E}
    (h : LowerOnRestrictions C (1-b)) (h₁ : x^2*b = a) (h₂ : x^2 ≤ 1) :
    LowerOnRestrictions (x • C) (1-a) := by
  intro U
  rw [LinearMap.smul_comp,scale_mass]
  have hi : (finrank ℂ U : ℝ) ≤ finrank ℂ S := by exact_mod_cast U.finrank_le
  have hh := mul_le_mul_of_nonneg_left (h U) (sq_nonneg x)
  linarith only [hh, mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hi),
    congrArg (fun r => r*(finrank ℂ S : ℝ)) h₁]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ S] in
theorem scale_range (R : Submodule ℂ S) (B : S →ₗ[ℂ] E) (x : ℝ) :
    R.map (x • B) ≤ R.map B := by
  rintro _ ⟨y,h,rfl⟩
  exact (R.map B).smul_of_tower_mem x ⟨y,h,rfl⟩

end MathLab.Fill
