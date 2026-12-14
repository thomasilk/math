import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

/-!
Statement only. No imports from the proposed proof.
The source has dimension n and the target projection P has rank D.
A fraction at most a-c of the source may be unavailable.
-/
noncomputable section
namespace Questions
open LinearMap Module Real Filter
open scoped InnerProductSpace Topology

section
variable {S E : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def hs2 (B : S →ₗ[ℂ] E) : ℝ := (LinearMap.trace ℂ E (B ∘ₗ B.adjoint)).re

def near (B : S →ₗ[ℂ] E) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℂ S,
    (finrank ℂ U : ℝ) - ε * finrank ℂ S ≤ hs2 (B ∘ₗ U.starProjection.toLinearMap)
end

/-- Smaller root. The expression stays well behaved when the two roots
are far apart and when the forbidden fraction is zero. -/
def rate (a c m : ℝ) : ℝ :=
  let v := m-a^2
  2*c^2/(v+2*a*c+sqrt (v*(v+4*c*(a-c))))

def count (r c D n : ℝ) (t : ℕ) : ℝ :=
  let z := max (r*D) (c*n)
  z * (1-(1-c*n/z)^t)

def payable (a c r L w : ℝ) : Prop :=
  if L*a < 1 then w ≤ 0 else
    ∀ t : ℕ, L*c/r < (t:ℝ)+1 → w ≤ r*(1-(1-(L*c/r)/(t+1))^t)

/-- Every system admits a subset. The predicate 'afford' takes D, n and
the number of copies. The lower bound takes D and n, in that order. -/
def Success (a c m : ℝ) (afford : ℝ → ℝ → ℕ → Prop) (lower : ℝ → ℝ → ℝ) : Prop :=
  ∀ (G S E : Type) [Group G] [Fintype G]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (ρ : G →* Module.End ℂ E) (P : Module.End ℂ E) (B : S →ₗ[ℂ] E) (R : Submodule ℂ S),
    (∀ (s : G) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) →
    P.IsSymmetricProjection → (∀ s, Commute P (ρ s)) →
    0 < (finrank ℂ (LinearMap.range P) : ℝ) → 0 < (finrank ℂ S : ℝ) →
    (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S →
    near (P ∘ₗ B) (1-a) →
    (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : G, hs2 (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card G : ℝ)*(m*(finrank ℂ S : ℝ)^2) →
    ∃ J : Finset G, afford (finrank ℂ (LinearMap.range P)) (finrank ℂ S) J.card ∧
      lower (finrank ℂ (LinearMap.range P)) (finrank ℂ S) ≤
        (finrank ℂ ↥(⨆ i ∈ J, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ)

/-- Coverage of at least w times the target rank at total cost at most L
times the target rank. Cost includes all input dimensions. -/
def ByPrice (a c m L w : ℝ) : Prop :=
  Success a c m (fun D n t => (t:ℝ)*n ≤ D*L) (fun D _ => w*D)

/-- A finite cyclic action defeats fraction w for every subset of at
most t distinct translates. The input-to-target ratio is exactly p. -/
def CountFailure (a c m p : ℝ) (t : ℕ) (w : ℝ) : Prop :=
  ∃ (G S E : Type) (_ : Group G) (_ : Fintype G) (_ : IsCyclic G)
    (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (_ : FiniteDimensional ℂ S)
    (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E)
    (ρ : G →* Module.End ℂ E) (P : Module.End ℂ E) (B : S →ₗ[ℂ] E) (R : Submodule ℂ S),
    (∀ (s : G) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    P.IsSymmetricProjection ∧ (∀ s, Commute P (ρ s)) ∧
    0 < (finrank ℂ (LinearMap.range P) : ℝ) ∧ 0 < (finrank ℂ S : ℝ) ∧
    (finrank ℂ S : ℝ) = p * finrank ℂ (LinearMap.range P) ∧
    (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S ∧
    near (P ∘ₗ B) (1-a) ∧
    (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : G, hs2 (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card G : ℝ)*(m*(finrank ℂ S : ℝ)^2) ∧
    ∀ L : Finset G, L.card ≤ t →
      (finrank ℂ ↥(⨆ i ∈ L, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) <
        w * finrank ℂ (LinearMap.range P)


/-- A finite cyclic action defeats fraction w for every affordable subset. -/
def PriceFailure (a c m L w : ℝ) : Prop :=
  ∃ (G S E : Type) (_ : Group G) (_ : Fintype G) (_ : IsCyclic G)
    (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (_ : FiniteDimensional ℂ S)
    (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E)
    (ρ : G →* Module.End ℂ E) (P : Module.End ℂ E) (B : S →ₗ[ℂ] E) (R : Submodule ℂ S),
    (∀ (s : G) (x y : E), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    P.IsSymmetricProjection ∧ (∀ s, Commute P (ρ s)) ∧
    0 < (finrank ℂ (LinearMap.range P) : ℝ) ∧ 0 < (finrank ℂ S : ℝ) ∧
    (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S ∧
    near (P ∘ₗ B) (1-a) ∧
    (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : G, hs2 (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card G : ℝ)*(m*(finrank ℂ S : ℝ)^2) ∧
    ∀ J : Finset G, (J.card:ℝ)*finrank ℂ S ≤ finrank ℂ (LinearMap.range P)*L →
      (finrank ℂ ↥(⨆ i ∈ J, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ) <
        w * finrank ℂ (LinearMap.range P)


/-- The parameters before both error tolerances are relaxed. -/
def aB (b : ℝ) := 1-5*(b^4)⁻¹
def cB (b : ℝ) := aB b - ((b^4)⁻¹)^2
def mB (b : ℝ) := 1+9*(b^4)⁻¹
def gap (b L : ℝ) :=
  let r := rate (aB b) (cB b) (mB b)
  1-r*(1-exp (-(L*cB b/r)))

/-! Main statements. -/

def Equation : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m →
    let r := rate a c m
    0 < r ∧ r ≤ 1 ∧ r*a ≤ c ∧ r*(1-r)*(m-a^2) = (c-r*a)^2

def FixedCount : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ t : ℕ,
    Success a c m (fun _ _ u => u ≤ t) (fun D n => count (rate a c m) c D n t)

def FixedSharp : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m →
    ∀ (p : ℚ) (t : ℕ) (w : ℝ), 0 < (p:ℝ) → a*p ≤ 1 →
      count (rate a c m) c 1 p t < w → CountFailure a c m p t w

def EveryBudget : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L w : ℝ, 0 ≤ L →
    payable a c (rate a c m) L w → ByPrice a c m L w

def EverySharp : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L w : ℝ, 0 ≤ L →
    ¬payable a c (rate a c m) L w → PriceFailure a c m L w

def ContinuousBound : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L : ℝ,
    let r := rate a c m
    1 ≤ L*a → 2 ≤ L*c/r → ByPrice a c m L (r*(1-exp (-(L*c/r))))

def ContinuousSharp : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L w : ℝ, 0 ≤ L →
    let r := rate a c m
    r*(1-exp (-(L*c/r))) < w → PriceFailure a c m L w

def Threshold : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L : ℝ, 0 < L →
    let r := rate a c m
    (¬PriceFailure a c m L (r*(1-exp (-(L*c/r))))) ↔ 1 ≤ L*a ∧ 2 ≤ L*c/r

def Unrounded : Prop :=
  ∀ b L : ℝ, 2 ≤ b → 2 ≤ L →
    ByPrice (aB b) (cB b) (mB b) L (1-gap b L)

def UnroundedSharp : Prop :=
  ∀ b L K : ℝ, 2 ≤ b → 0 ≤ L → K < gap b L →
    PriceFailure (aB b) (cB b) (mB b) L (1-K)

def Simple : Prop :=
  ∀ b L : ℝ, 2 ≤ b → 2 ≤ L →
    ByPrice (aB b) (cB b) (mB b) L (1-19/b^4-exp (-L))

def Double : Prop :=
  ∀ b : ℝ, 2 ≤ b →
    ByPrice (aB b) (cB b) (mB b) (2*log (1+2*b^2)) (1-77/(4*b^4))

def Bracket : Prop :=
  ∀ b L : ℝ, 2 ≤ b → 0 < L →
    19-196*(b^4)⁻¹-84/L ≤ b^4*(gap b L-exp (-L)) ∧ b^4*(gap b L-exp (-L)) ≤ 19

def Growing : Prop :=
  ∀ L : ℝ → ℝ, Tendsto L atTop atTop →
    Tendsto (fun b => b^4*(gap b (L b)-exp (-(L b)))) atTop (𝓝 19)

def SingleLimit : Prop :=
  Tendsto (fun b => b^4*(gap b (log (1+2*b^2))-1/(2*b^2))) atTop (𝓝 (75/4))

def DoubleLimit : Prop :=
  Tendsto (fun b => b^4*gap b (2*log (1+2*b^2))) atTop (𝓝 (77/4))

def SingleLimitSharp : Prop :=
  ∀ K : ℝ, K < 75/4 → ∀ᶠ b : ℝ in atTop,
    PriceFailure (aB b) (cB b) (mB b) (log (1+2*b^2)) (1-(1/(2*b^2)+K/b^4))

def DoubleLimitSharp : Prop :=
  ∀ K : ℝ, K < 77/4 → ∀ᶠ b : ℝ in atTop,
    PriceFailure (aB b) (cB b) (mB b) (2*log (1+2*b^2)) (1-K/b^4)

/-! Finite calculation for the range below two. -/

def entry (r c L : ℝ) (i : ℕ) := r*(1-(1-(L*c/r)/(i+1))^i)
def endIndex (h : ℝ) := max 1 ⌈h/(2-h)-1⌉₊
def minimumAt (r c L : ℝ) (t : ℕ) : Prop :=
  1 ≤ t ∧ (1 < t → entry r c L t < entry r c L (t-1)) ∧ entry r c L t ≤ entry r c L (t+1)

def Finite : Prop :=
  ∀ a c r L w : ℝ, 0 < r → 1 ≤ L*a → 1 ≤ L*c/r → L*c/r < 2 →
    (payable a c r L w ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ endIndex (L*c/r) → w ≤ entry r c L t)

def Locate : Prop :=
  ∀ r c L : ℝ, 0 < r → 1 ≤ L*c/r → L*c/r < 2 →
    ∃ t : ℕ, t ≤ endIndex (L*c/r) ∧ minimumAt r c L t ∧
      ∀ i : ℕ, 1 ≤ i → (entry r c L i ≤ entry r c L (i+1) ↔ t ≤ i)

def Neighbors : Prop :=
  ∀ a c r L w : ℝ, 0 < r → 1 ≤ L*a → 1 ≤ L*c/r → L*c/r < 2 →
    ∀ t : ℕ, minimumAt r c L t → (payable a c r L w ↔ w ≤ entry r c L t)

def Half : Prop :=
  ∀ a c r L w : ℝ, 0 < r → 1 ≤ L*a → 1 ≤ L*c/r →
    (minimumAt r c L 1 ↔ L*c/r ≤ 3/2) ∧
    (L*c/r ≤ 3/2 → (payable a c r L w ↔ w ≤ L*c/2))

end Questions
