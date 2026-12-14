import MathLab.FrameRateClosed
import MathLab.FrameBudgetProportion

/-! Full guarantees for the exact rate, including the zero-variance endpoint. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Γ →* Module.End ℂ E}
variable {a c m r : ℝ} {P : Module.End ℂ E} {B : S →ₗ[ℂ] E}

theorem enough_copies
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    (hc : 0 < c) (hle : c ≤ a) (hm : a^2 ≤ m)
    (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (1-a))
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*(m*(finrank ℂ S : ℝ)^2)) (t : ℕ) :
    ∃ s : Finset Γ, s.card ≤ t ∧
      guaranteed (rate a c m) c (finrank ℂ (LinearMap.range P)) (finrank ℂ S) t ≤
      (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  refine close_rate (f := fun z => guaranteed z c (finrank ℂ (LinearMap.range P)) (finrank ℂ S) t)
    hc hle hm ?_ (fun _ H _ => exact_count hρ hP hcomm H R hD hn hR hl hu t)
  unfold guaranteed
  have hh : 0 < max (rate a c m * finrank ℂ (LinearMap.range P)) (c * finrank ℂ S) :=
    (mul_pos hc hn).trans_le (le_max_right ..)
  fun_prop (disch := exact hh.ne')

theorem enough_budget
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    (hc : 0 < c) (hle : c ≤ a) (hm : a^2 ≤ m)
    (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (1-a))
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*(m*(finrank ℂ S : ℝ)^2))
    {L : ℝ} (ha : 1 ≤ L*a) (hb : 2 ≤ L*c/rate a c m) :
    ∃ s : Finset Γ,
      (s.card : ℝ) * finrank ℂ S ≤ finrank ℂ (LinearMap.range P) * L ∧
      (rate a c m*finrank ℂ (LinearMap.range P)) * (1-Real.exp (-(L*c/rate a c m))) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  refine close_rate (f := fun z =>
    (z*finrank ℂ (LinearMap.range P)) * (1-Real.exp (-(L*c/z)))) hc hle hm ?_ ?_
  · fun_prop (disch := exact (rate_pos hc hle hm).ne')
  intro z H hz
  exact many_cost hρ hP hcomm H R hD hn hR hl hu ha ((le_div_iff₀ H.fraction).mpr
    ((mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)).trans
      ((le_div_iff₀ (rate_pos hc hle hm)).mp hb)))

end MathLab.Fill
