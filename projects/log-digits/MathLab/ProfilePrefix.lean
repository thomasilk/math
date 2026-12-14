module

public import MathLab.ProfileDense

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- Even at an endpoint of a greedy cell there is a right neighborhood
with the same finite string of digits. -/
theorem digits_right (ht : seed ≤ t) (N : ℕ) :
    ∃ w : ℝ, t < w ∧ ∀ v : ℝ, t < v → v < w → ∀ i < N, greedy v i = greedy t i := by
  induction N generalizing t with
  | zero => exact ⟨t+1,by linarith,by intros;omega⟩
  | succ N ih =>
    obtain ⟨u,hu,hu'⟩ := ih (step ht).1
    obtain ⟨w,hw,hb⟩ := branch ht hu
    refine ⟨w,hw,?_⟩
    intro v hl hv
    obtain ⟨hd,h1,h2⟩ := hb v hl hv
    rintro (_|i) hi
    · exact hd
    · exact hu' _ h1 h2 i (by omega)

/-- Any prescribed finite observation and any tolerance are compatible
with every admissible exact height sequence. -/
def Indistinguishable (a : ℕ → ℕ) : Prop :=
  ∀ t u : ℝ, seed ≤ t → t < u → ∀ N : ℕ,
    ∃ v : ℝ, t < v ∧ v < u ∧
      (∀ i < N, greedy v i = greedy t i) ∧ ∀ i, At (orbit v i:ℂ) (a i)

theorem hidden (hd : Discrepancy) (h : Shape a) : Indistinguishable a := by
  intro t u ht hu N
  obtain ⟨w,hw,hw'⟩ := digits_right ht N
  obtain ⟨v,hv,hv',he⟩ := frequent hd h t _ ht (lt_min hu hw)
  exact ⟨v,hv,hv'.trans_le (min_le_left _ _),hw' v hv (hv'.trans_le (min_le_right _ _)), he⟩

theorem Indistinguishable.greedy (h : Indistinguishable a) : GreedyProfile a := by
  obtain ⟨v,hv,hu,_,he⟩ := h seed 2 le_rfl (by linarith [seed_bounds.2]) 0
  exact ⟨v,hv.le,hu.le,he⟩

end MathLab.ElPaths.Levels

