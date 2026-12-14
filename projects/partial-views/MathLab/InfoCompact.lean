module

public import MathLab.InfoBase

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

instance : TopologicalSpace (Law A) := TopologicalSpace.induced Law.mass inferInstance

theorem continuous_mass (a : A) : Continuous fun p : Law A => p a :=
  (continuous_apply a).comp (continuous_induced_dom (f := Law.mass))

theorem continuous_H : Continuous (fun p : Law A => p.H) :=
  continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp (continuous_mass a)

theorem continuous_H_map (f : A → B) :
    Continuous fun p : Law A => (p.map f).H := by
  refine continuous_finsetSum _ fun b _ => Real.continuous_negMulLog.comp ?_
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases h : f a = b
  · simpa [h] using continuous_mass a
  · simp [h, continuous_const]

theorem simplex : IsCompact (Set.univ : Set (Law A)) := by
  rw [(Topology.IsInducing.induced (Law.mass (X := A))).isCompact_iff]
  have he : Law.mass '' (Set.univ : Set (Law A)) =
      {r : A → ℝ | ∀ a, r a ∈ Set.Icc 0 1} ∩ {r | ∑ a, r a = 1} := by
    ext r
    constructor
    · rintro ⟨p, _, rfl⟩
      exact ⟨fun a => ⟨p.nonneg a, p.bound a⟩, p.total⟩
    · rintro ⟨hr, ht⟩
      exact ⟨⟨r, fun a => (hr a).1, ht⟩, Set.mem_univ _, rfl⟩
  rw [he]
  exact (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right
    (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)

/-- Maximize the score, breaking ties by largest input entropy. -/
theorem tie_break [Nonempty A] {S : Law A → ℝ} (h : Continuous S) :
    ∃ p, (∀ q, S q ≤ S p) ∧ (∀ q, S p ≤ S q → q.H ≤ p.H) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨p, _, hp⟩ := simplex.exists_isMaxOn ⟨pure a, Set.mem_univ _⟩ h.continuousOn
  have hc := simplex.inter_right (isClosed_le (continuous_const (y := S p)) h)
  obtain ⟨q, hq, hmax⟩ := hc.exists_isMaxOn
    ⟨p, Set.mem_univ _, le_rfl⟩ continuous_H.continuousOn
  exact ⟨q, fun r => (hp (Set.mem_univ r)).trans hq.2,
    fun r hr => hmax ⟨Set.mem_univ r, le_trans hq.2 hr⟩⟩

end Law

end MathLab.FiniteInfo

