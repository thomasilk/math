import MathLab.FrameTwoRank
import Mathlib.Data.ZMod.Basic

/-! What it means for a proposed higher guarantee to fail.
The counterexample must be an actual cyclic unitary action. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
namespace Two


def hard (a c m p : ℝ) (t : ℕ) (w : ℝ) : Prop :=
  ∃ (G S E : Type) (_ : Group G) (_ : Fintype G) (_ : IsCyclic G)
    (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (_ : FiniteDimensional ℂ S)
    (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E)
    (ρ : G →* Module.End ℂ E) (P : Module.End ℂ E) (B : S →ₗ[ℂ] E) (R : Submodule ℂ S),
    (∀ (s : G) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    P.IsSymmetricProjection ∧ (∀ s, Commute P (ρ s)) ∧
    0 < (finrank ℂ (LinearMap.range P) : ℝ) ∧ 0 < (finrank ℂ S : ℝ) ∧
    (finrank ℂ S : ℝ) = p * finrank ℂ (LinearMap.range P) ∧
    (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S ∧
    LowerOnRestrictions (P ∘ₗ B) (1-a) ∧
    (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : G, mass (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card G : ℝ)*(m*(finrank ℂ S : ℝ)^2) ∧
    ∀ L : Finset G, L.card ≤ t →
      (finrank ℂ ↥(⨆ i ∈ L, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) <
        w * finrank ℂ (LinearMap.range P)

def width (M k x : ℕ) : ℝ := ((M.choose k * x : ℕ) : ℝ)
def fraction (M k : ℕ) : ℝ := (k:ℝ)/M

/-- Scalar specifications for one member of the family. X and Y are
block widths. q and u are the hit probabilities in the two blocks. -/
structure Fits (a c m p : ℝ) (t : ℕ) (w : ℝ) (M k l x y d : ℕ) : Prop where
  positive : 0 < M
  aspect : 0 < p
  dimension : 0 < width M k x + width M l y
  total : fraction M k * width M k x + fraction M l * width M l y + d =
    p*(width M k x + width M l y)
  kept : fraction M l * width M l y ≤ (a-c)*(p*(width M k x + width M l y))
  full : a*(p*(width M k x + width M l y)) ≤
    fraction M k * width M k x + fraction M l * width M l y
  moment : (width M k x + width M l y) *
      ((fraction M k)^2 * width M k x + (fraction M l)^2 * width M l y) ≤
    m*(p*(width M k x + width M l y))^2
  small : width M k x - width (M-t) k x < w*(width M k x + width M l y)

variable {G : Type} [Group G] [Fintype G]
variable {a c m p w : ℝ} {M k l x y d t : ℕ}

theorem hit_ratio :
    ((hit {1} : Finset (Index G k x d)).card : ℝ) =
      fraction (Fintype.card G) k * width (Fintype.card G) k x := by
  have hp : 0 < (Fintype.card G : ℝ) := by positivity
  rw [fraction, div_mul_eq_mul_div, eq_div_iff hp.ne', mul_comm]
  exact hit_count

end Two

end MathLab.Fill.Stars
