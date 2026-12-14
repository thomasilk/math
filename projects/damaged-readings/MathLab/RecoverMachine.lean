module

public import MathLab.RecoverGraph

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {J : Type} [Fintype J] {M : Machine K I J}
 {s : Finset K} {W : Reports K (I ⊕ J)} {h u v : ℕ} {d : ℤ}

omit [Fintype I] in
theorem value_of_affordable {r : I → ℤ} {f : Curve K I}
    {W : Reports K I} (hf : affordable s W r d f) (y : K) :
    atPoint y f ∈ fiber s W r y d := by
  rw [← all_answers]
  exact Submodule.subset_span ⟨f,hf,rfl⟩

omit [Fintype J] in
theorem supply (hm : ∀ j i, within (M j i) h)
    (hc : ∀ i, (bad s W (col M i)).card ≤ u) (y : K) :
    graph M y ≤ fiber s W (bias I J h) y u := by
  intro x hx
  rw [by_columns hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine value_of_affordable (fun a => (cols_cost hm i a).mono ?_) y
  have := hc i
  omega

theorem verify_graph (hm : ∀ j i, within (M j i) h)
    (hr : ∀ j, (bad s (tests W) (checkRow M j)).card ≤ v) (y : K)
    (hd : d + h + v < s.card) : fiber s W (bias I J h) y d ≤ graph M y := by
  rw [by_rows]
  intro j
  apply fiber_sound (show d + ((h:ℤ)+v) < s.card from by omega)
  refine value_of_affordable (fun a => (rows_cost hm j a).mono ?_) y
  have := hr j
  omega

/-- Polynomial matrix recovery from arbitrary linear relations. Count a
failure of a column when its graph vector is outside the supplied relation.
Count a failure of a row when the relation allows a violation of that row.
The exception sets may differ for every column and row. -/
theorem recover_machine (hm : ∀ j i, within (M j i) h)
    (hc : ∀ i, (bad s W (col M i)).card ≤ u)
    (hr : ∀ j, (bad s (tests W) (checkRow M j)).card ≤ v)
    (hu : (u:ℤ) ≤ d) (hv : d + h + v < s.card) (y : K) :
    fiber s W (bias I J h) y d = graph M y :=
  le_antisymm (verify_graph hm hr y hv) ((supply hm hc y).trans (fiber_mono _ _ _ _ hu))

/-- The output graphs are fixed by the data even when we know only the
degree bound. We may infer the budget split from a rank calculation. -/
theorem identify_machine (hm : ∀ j i, within (M j i) h)
    (hc : ∀ i, (bad s W (col M i)).card ≤ u)
    (hr : ∀ j, (bad s (tests W) (checkRow M j)).card ≤ v)
    (ht : u + h + v < s.card) (y : K) :
    explains s W (bias I J h) y (graph M y) :=
  classification.mpr ⟨u,recover_machine hm hc hr le_rfl (by omega) y⟩

end MathLab.Recovery

