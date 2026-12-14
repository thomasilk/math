module

public import MathLab.MessageAbsolute

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem exclude28 : ¬ Unlimited 2 28 := by
  exact no_method (by decide) (by decide)
    (below (q 1000) _ (by decide +kernel)) (above (q 4000) _ (by decide +kernel))
    (below (q 1500) _ (by decide +kernel)) (above (q 3485) _ (by decide +kernel))
    [0,1,0,0,1] (by decide) (by decide +kernel)

theorem exclude109 : ¬ Unlimited 3 109 := by
  exact no_method (by decide) (by decide)
    (below (q 1000) _ (by decide +kernel)) (above (q 5000) _ (by decide +kernel))
    (below (q 1748) _ (by decide +kernel)) (above (q 4738) _ (by decide +kernel))
    [0,1,1,1] (by decide) (by decide +kernel)

theorem exclude370 : ¬ Unlimited 4 370 := by
  exact no_method (by decide) (by decide)
    (below (q 1000) _ (by decide +kernel)) (above (q 6000) _ (by decide +kernel))
    (below (q 1935) _ (by decide +kernel)) (above (q 5930) _ (by decide +kernel))
    [0,1,0,1,2] (by decide) (by decide +kernel)

theorem exclude110 : ¬ Delay 3 110 0 := by
  exact no_causal (by decide)
    (below (q 1748) _ (by decide +kernel)) (above (q 4743) _ (by decide +kernel))
    [0,1,1,1] (by decide) (by decide +kernel)

theorem exclude373 : ¬ Delay 4 373 0 := by
  exact no_causal (by decide)
    (below (q 1936) _ (by decide +kernel)) (above (q 5935) _ (by decide +kernel))
    [1,0,3,0,1,3] (by decide) (by decide +kernel)

end MathLab.LogCode.Residue

