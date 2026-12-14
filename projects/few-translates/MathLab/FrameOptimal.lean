import MathLab.FrameExtreme
import MathLab.FrameSharp
import MathLab.FrameBudgetSharp
import Mathlib.Data.ZMod.Basic

/-!
Sharpness of both constants among all finite unitary representations
under the given tolerance assumptions. In fact cyclic groups suffice.
-/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical

open Filter

theorem cyclic_counter {N : ℕ} (hn : 4 ≤ N) {C K : ℝ}
    (hb : ∀ t : ℕ, t * active N / N ≤ C * Real.log (1+2*(N:ℝ)) →
      K < N * (1-active N + active N *
        (((N^4-t).choose (N^3) : ℝ) / ((N^4).choose (N^3) : ℝ)))) :
    Counter N C K := by
  have hp : 0 < N := by omega
  let : NeZero (N^4) := ⟨by positivity⟩
  let G := Multiplicative (ZMod (N^4))
  have hg : Fintype.card G = N^4 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  let I := Index G (N^3) (copies N) (idle N)
  exact realize hn hg (EuclideanSpace.basisFun I ℂ) hb

theorem optimal_loss (K : ℝ) (hk : K < 7/8) : ∀ᶠ N in atTop, Counter N 1 K := by
  filter_upwards [eventually_ge_atTop 4, star_sharp hk] with N hn hb
  apply cyclic_counter hn
  simpa only [one_mul] using hb

theorem optimal_budget (C K : ℝ) (hc : C < 1) : ∀ᶠ N in atTop, Counter N C K := by
  filter_upwards [eventually_ge_atTop 4, star_budget_sharp hc K] with N hn hb
  exact cyclic_counter hn hb

end MathLab.Fill.Stars

