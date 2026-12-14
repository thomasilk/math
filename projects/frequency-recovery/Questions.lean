import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
Statements using Mathlib alone. An input may be any uniformly
approximated series of complex waves. No prime formula or approximation
theorem about π is assumed except where explicitly stated.
-/
noncomputable section
namespace Questions
open Real Filter Topology
variable {d : ℕ}

def turn (u : ℝ) : ℂ := Complex.exp (Complex.I * ↑(2 * π * u))

def pulse (m : ℕ) (u : ℝ) : ℂ :=
  (∑ l ∈ Finset.range m, turn u ^ l) / m

def response (m : ℕ) (u : ℝ) : List ℝ → ℂ
  | [] => 1
  | a :: as => pulse m (u * a) * response m u as

def steps {d : ℕ} (a : Fin d → ℝ) : List ℝ := 1 :: List.ofFn a

def repeated (r : ℕ) (L : List ℝ) : List ℝ := (List.replicate r L).flatten

def average (m : ℕ) : List ℝ → (ℝ → ℂ) → ℝ → ℂ
  | [], F, t => F t
  | a :: L, F, t =>
    (∑ l ∈ Finset.range m, average m L F (t + a * l)) / m

def mixture (z : ℂ) (c : ℕ → ℂ) (g : ℕ → ℝ) (s : ℝ) : ℂ :=
  z + ∑' i, c i * turn (g i * s)

def weight (g : ℕ → ℝ) (c : ℕ → ℂ) (s : ℝ) (i : ℕ) :=
  ‖c i‖ * (1 + |g i|) ^ s

def Lower (a : Fin d → ℝ) (L κ : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H →
    ∀ p : Fin d → ℤ, (L * H) ^ (-κ) ≤ ‖fun i => (q : ℝ) * a i - p i‖

def Good (a : Fin d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 ≤ L ∧ Lower a L (1 / (d : ℝ) + ε)

def Recover (a : Fin d → ℝ) : Prop :=
  ∀ (σ δ : ℝ), 0 < σ → σ < (d : ℝ) → 0 < δ →
    ∀ (g : ℕ → ℝ) (c : ℕ → ℂ), (∀ i, δ ≤ |g i|) →
    (∀ s : ℝ, 0 ≤ s → s < 1 → Summable (weight g c s)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 0 < m → ∀ (t E : ℝ) (z : ℂ) (F : ℝ → ℂ),
      (∀ u ≥ t, ‖F u - mixture z c g u‖ ≤ E) →
      ‖average m (repeated d (steps a)) F t - z‖ ≤ E + C / (m : ℝ) ^ σ

def Rate (a : Fin d → ℝ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ u : ℝ, 1 ≤ |u| →
    (m : ℝ) ^ σ * ‖response m u (repeated d (steps a))‖ ≤ C * |u|

def in_grid (a : Fin d → ℝ) (M t : ℝ) : Prop :=
  ∃ (l : ℤ) (k : Fin d → ℤ), (∀ j, |(k j : ℝ)| ≤ M) ∧
    t = l + ∑ j, (k j : ℝ) * a j

def sample (q : ℤ) (t : ℝ) : ℝ := (turn ((q : ℝ) * t)).re / q

def spectrum (ν : ℝ) (z : ℂ) (c : ℕ → ℂ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  z * turn (ν * t) + ∑' i, c i * turn (f i * t)

def shift (ν : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ := turn (-(ν * t)) * F t

def read (a : Fin d → ℝ) (m : ℕ) (ν : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  average m (repeated d (steps a)) (shift ν F) t

def piSteps (d : ℕ) (i : Fin d) : ℝ := π ^ (i.val + 1)

/-- The arithmetic input for π. This is the lower-bound half of the
approximation theorem used in the separate OpenAI connection. -/
def PiInput (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
    ∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
      H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i => (q : ℝ) * π ^ (i.val + 1) - p i‖

def Recovery : Prop := ∀ d : ℕ, 1 ≤ d → PiInput d → Recover (piSteps d)

def Equivalence : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ), 0 < d → (∀ i, 0 ≤ a i) → (Recover a ↔ Good a)

def ExactRate : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ) (σ : ℝ), 0 < σ → σ ≤ (d : ℝ) →
    (Rate a σ ↔ ∃ L : ℝ, 1 ≤ L ∧ Lower a L (1 / σ))

def Obstruction : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ) (σ : ℝ), 0 < d → Rate a σ → σ ≤ (d : ℝ)

def Lattice : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ) (M : ℝ), 0 ≤ M →
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ (2 + 4 * π * d * M) ^ d ∧
      ∀ (k : ℕ) (p t : Fin k → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, in_grid a M (t i)) →
        1 / (2 * (2 + 4 * π * d * M) ^ d) ≤ ∑ i, p i * sample q (t i)

/-- The hypotheses describe an observed signal with k copies of one
tone of known positive weight w, separated from all the other tones. -/
def Copies : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ), 0 < d → (∀ i, 0 ≤ a i) → Good a →
    ∀ (ν δ w : ℝ) (k : ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ) (F : ℝ → ℂ),
    0 < δ → 0 < w → (∀ i, δ ≤ |f i - ν|) →
    (∀ s : ℝ, 0 ≤ s → s < 1 → Summable (weight (fun i => f i - ν) c s)) →
    Tendsto (fun u => ‖F u - spectrum ν (((k : ℝ) * w : ℝ) : ℂ) c f u‖) atTop (𝓝 0) →
    ∀ (m : ℕ → ℕ) (t : ℕ → ℝ), Tendsto m atTop atTop → Tendsto t atTop atTop →
      ∀ᶠ n in atTop, round ((read a (m n) ν F (t n)).re / w) = (k : ℤ)

def positive_sum (c f : ℕ → ℝ) (t : ℝ) := ∑' i, (c i : ℂ) * turn (f i * t)

def two_sided (m r : ℕ) (b ν : ℝ) (F : ℝ → ℂ) : ℝ :=
  let J := repeated r [b]
  (average m (J.map Neg.neg) (average m J (shift ν F)) 0).re

/-- Each selected index carries at least w mass. The upper bound
controls the total number of indices, including repeated frequencies. -/
def Count : Prop :=
  ∀ (m r : ℕ) (c f : ℕ → ℝ) (F : ℝ → ℂ) (b ν w X : ℝ) (I : Finset ℕ),
    0 < m → Summable c → (∀ i, 0 ≤ c i) → F = positive_sum c f →
    0 < X → X ≤ π → (∀ i ∈ I, w ≤ c i) →
    (∀ i ∈ I, (m : ℝ) * |π * ((f i - ν) * b)| ≤ X) →
    (I.card : ℝ) * (w * sinc X ^ (2*r)) ≤ two_sided m r b ν F

/-- The factor 2π converts turns to radians. A short interval drop
bound D controls frequencies beyond the first half turn. -/
def Find : Prop :=
  ∀ (m r : ℕ) (c f : ℕ → ℝ) (F : ℝ → ℂ) (b ν h D Y : ℝ),
    0 < m → Summable c → (∀ i, 0 ≤ c i) → F = positive_sum c f →
    0 < Y → Y ≤ π / 2 →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (F 0).re - (F (h*t)).re ≤ D) →
    (∀ i, π / 2 < |π * ((f i - ν) * b)| → 2 ≤ |2 * π * (f i * h)|) →
    (1 / ((m : ℝ) * sin Y)) ^ (2*r) * (F 0).re + 2 * D < two_sided m r b ν F →
    ∃ i, |π * ((f i - ν) * b)| < Y

end Questions
