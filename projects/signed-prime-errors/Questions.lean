import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
Geometric sampling and a finite certificate, stated with Mathlib alone.
The representation by oscillating terms, the convergence of the error,
and the numerical inequalities are hypotheses. No Dirichlet theorem,
zero-location assertion or numerical oracle is imported.
-/
noncomputable section
namespace Questions
open Filter Real Topology

def wave (g c : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑' i, (c i : ℂ) * Complex.exp ((↑(g i * log x) : ℂ) * Complex.I)).re

def frequent (P : ℕ → Prop) : Prop :=
  ∃ L : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≤ N + L ∧ P n

def Blocks : Prop :=
  ∀ (F : ℝ → ℝ) (g c : ℕ → ℝ) (b : ℝ) (k : ℕ) (U : Set ℝ),
    Summable (fun i => |c i|) →
    Tendsto (fun x => F x - wave g c x) atTop (𝓝 0) →
    1 < b → U ∈ 𝓝 (wave g c (b ^ k)) → frequent (fun n => F (b ^ n) ∈ U)

def edge (α A B x : ℝ) : ℝ :=
  A * x - B - α * ((x - 1) * log x)

/-- A list of r positive intervals covers [a,b]. Each displayed edge
underestimates √x F(x) on its interval. Only its endpoint tests remain. -/
def Certify : Prop :=
  ∀ (r : ℕ) (F : ℝ → ℝ) (α δ a b : ℝ) (l u A B : Fin r → ℝ),
    0 ≤ α → 0 ≤ δ →
    (∀ x, a ≤ x → x ≤ b → ∃ i, x ∈ Set.Icc (l i) (u i)) →
    (∀ i, 0 < l i) →
    (∀ i, δ * √(u i) < edge α (A i) (B i) (l i)) →
    (∀ i, δ * √(u i) < edge α (A i) (B i) (u i)) →
    (∀ i x, x ∈ Set.Icc (l i) (u i) → edge α (A i) (B i) x ≤ F x * √x) →
    ∀ x, a ≤ x → x ≤ b → δ < F x

def Signs : Prop :=
  ∀ (F : ℝ → ℝ) (g c : ℕ → ℝ) (b : ℝ),
    Summable (fun i => |c i|) →
    Tendsto (fun x => F x - wave g c x) atTop (𝓝 0) →
    wave g c 1 < -(912/100) →
    (∀ x, 10000 ≤ x → x ≤ 1000000000 → 3/1000 < wave g c x) →
    1 < b → b ≤ 1000000000 →
    frequent (fun n => F (b ^ n) < -(912/100)) ∧ frequent (fun n => 3/1000 < F (b ^ n))

def Binary : Prop :=
  ∀ (F : ℝ → ℝ) (g c : ℕ → ℝ),
    Summable (fun i => |c i|) →
    Tendsto (fun x => F x - wave g c x) atTop (𝓝 0) →
    234/1000 < wave g c (2 ^ 19) → frequent (fun n => 234/1000 < F (2 ^ n))

end Questions
