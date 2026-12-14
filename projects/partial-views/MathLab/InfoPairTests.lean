module

public import MathLab.InfoFast

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs

/- Independent path to 164, via the general formula. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem same :
    IsGreatest {k : ℕ | ∃ s : Finset (Fin 32 × Fin 32 × Fin 32),
      tracks s 32 32 32 ∧ s.card = k} 164 := by
  have h : run 32 32 32 32 32 32 = 164 := by decide
  rw [← h]
  exact greatest .. 

/- Uneven budgets, checked by kernel reduction. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem unequal :
    IsGreatest {k : ℕ | ∃ s : Finset (Fin 16 × Fin 16 × Fin 16),
      tracks s 19 70 7 ∧ s.card = k} 80 := by
  have h : run 16 16 16 19 70 7 = 80 := by decide
  rw [← h]
  exact greatest ..

end Pairs

end MathLab.FiniteInfo

