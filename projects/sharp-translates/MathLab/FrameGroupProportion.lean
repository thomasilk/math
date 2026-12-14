import MathLab.FrameProportion

/-! Finite unitary actions with independent bounds on the full trace,
retained trace and second moment. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
variable {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Γ →* Module.End ℂ E}
variable {a c m r : ℝ} {P : Module.End ℂ E} {B : S →ₗ[ℂ] E}

theorem group_proportion
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    (H : AdmissibleRate a c m r) (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (1-a))
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*(m*(finrank ℂ S : ℝ)^2))
    {L q : ℝ} (hL : 0 ≤ L)
    (hcap : L ≤ max (r * finrank ℂ (LinearMap.range P)) (c * finrank ℂ S))
    (hq : q ≤ 1) (hm : L*q ≤ c * finrank ℂ S) (t : ℕ) :
    ∃ s : Finset Γ, s.card ≤ t ∧
      L * (1 - (1 - q)^t) ≤ (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  have hi (s : Γ) : LowerOnRestrictions (P ∘ₗ ρ s ∘ₗ B) (1-a) := by
    intro U
    change _ ≤ mass ((P * ρ s) ∘ₗ B ∘ₗ proj U)
    rw [(hcomm s).eq]
    change _ ≤ mass (ρ s ∘ₗ (P ∘ₗ B) ∘ₗ proj U)
    rw [mass_translate hρ]
    exact hl U
  refine proportion uniform_pos uniform_sum (LinearMap.range P)
    (fun s => LinearMap.range_comp_le_range _ _) H R hD hn hR hi ?_ hL hcap hq hm t
  have hc := average_compress uniform uniform_pos hP (fun i => ρ i ∘ₗ B)
  refine (mul_le_mul_of_nonneg_left hc hD.le).trans ?_
  rw [orbit_average hρ, mul_left_comm, inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card Γ : ℝ))]
  exact hu

/-- Guaranteed number of dimensions at a fixed number of copies. -/
def guaranteed (r c D n : ℝ) (t : ℕ) : ℝ :=
  let Z := max (r*D) (c*n)
  Z * (1-(1-c*n/Z)^t)

theorem exact_count
    (hρ : ∀ (s : Γ) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hP : P.IsSymmetricProjection) (hcomm : ∀ s, Commute P (ρ s))
    (H : AdmissibleRate a c m r) (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ (LinearMap.range P) : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S)
    (hl : LowerOnRestrictions (P ∘ₗ B) (1-a))
    (hu : (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*(m*(finrank ℂ S : ℝ)^2)) (t : ℕ) :
    ∃ s : Finset Γ, s.card ≤ t ∧
      guaranteed r c (finrank ℂ (LinearMap.range P)) (finrank ℂ S) t ≤
      (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) := by
  have hz := (mul_pos H.positive hn).trans_le (le_max_right (r*finrank ℂ (LinearMap.range P)) _)
  exact group_proportion hρ hP hcomm H R hD hn hR hl hu hz.le le_rfl
    ((div_le_one hz).mpr (le_max_right ..)) (mul_div_cancel₀ _ hz.ne').le t

end MathLab.Fill
