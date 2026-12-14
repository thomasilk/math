import MathLab.FrameSmallAspect

/-! A genuine obstruction at a given total budget. Only the cost of the
selected translates is restricted. No rounding convention enters the definition. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
namespace Two

def costly (a c m L w : ℝ) : Prop :=
  ∃ (G S E : Type) (_ : Group G) (_ : Fintype G) (_ : IsCyclic G)
    (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (_ : FiniteDimensional ℂ S)
    (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E)
    (ρ : G →* Module.End ℂ E) (P : Module.End ℂ E) (B : S →ₗ[ℂ] E) (R : Submodule ℂ S),
    (∀ (s : G) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    P.IsSymmetricProjection ∧ (∀ s, Commute P (ρ s)) ∧
    0 < (finrank ℂ (LinearMap.range P) : ℝ) ∧ 0 < (finrank ℂ S : ℝ) ∧
    (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S ∧
    LowerOnRestrictions (P ∘ₗ B) (1-a) ∧
    (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : G, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card G : ℝ)*(m*(finrank ℂ S : ℝ)^2) ∧
    ∀ J : Finset G, (J.card:ℝ)*finrank ℂ S ≤ finrank ℂ (LinearMap.range P)*L →
      (finrank ℂ ↥(⨆ i ∈ J, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) <
        w * finrank ℂ (LinearMap.range P)


open Real
variable {a c m p r L w : ℝ}

theorem cost_from_count
    (hp : 0 < p) (h : hard a c m p ⌊L/p⌋₊ w) : costly a c m L w := by
  obtain ⟨G,S,E,iG,iF,iC,iS,jS,fS,iE,jE,fE,ρ,P,B,R,hρ,hP,hC,hD,hn,he,hR,hl,hu,hs⟩ := h
  refine ⟨G,S,E,iG,iF,iC,iS,jS,fS,iE,jE,fE,ρ,P,B,R,hρ,hP,hC,hD,hn,hR,hl,hu,?_⟩
  intro J hJ
  apply hs
  rw [he] at hJ
  apply Nat.le_floor
  rw [le_div_iff₀ hp]
  exact le_of_mul_le_mul_right (by rw [mul_assoc,mul_comm L];exact hJ) hD

theorem cost_barrier (hc : 0 < c) (hr : 0 < r)
    (H : ∀ (p : ℚ) (t : ℕ), 0 < (p:ℝ) → a*p ≤ 1 →
      guaranteed r c 1 p t < w → hard a c m p t w)
    (hL : 0 ≤ L) (hw : r*(1-exp (-(L*c/r))) < w) :
    costly a c m L w := by
  obtain ⟨p,hp,hpa,hpc,hprice⟩ := small_ratio c hr hw a
  apply cost_from_count hp
  apply H p _ hp hpa
  rw [guaranteed,mul_one,max_eq_left hpc.le]
  have ht := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hL hp.le))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (survival_price hc hp hpc ht) 1) hr.le).trans_lt hprice

end Two

end MathLab.Fill.Stars
