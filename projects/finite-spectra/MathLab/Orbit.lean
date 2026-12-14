import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-!
Powers and commuting maps. This file only uses Mathlib.
The hypothesis is the property Anthropic calls 'OnL2', applied to a fixed operator.
No Hilbert-space structure is needed for these consequences.
-/

noncomputable section
namespace MathLab

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {T : H →L[ℂ] H}

def NoMiddle (T : H →L[ℂ] H) : Prop :=
  ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
    (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- A nonzero stable space is dense, even if it is not itself closed. -/
theorem NoMiddle.dense (hT : NoMiddle T) (M : Submodule ℂ H)
    (hne : M ≠ ⊥) (stable : ∀ x ∈ M, T x ∈ M) :
    Dense (M : Set H) := by
  have maps : Set.MapsTo T (M : Set H) (M : Set H) := fun x hx => stable x hx
  have inv : ∀ x ∈ M.topologicalClosure, T x ∈ M.topologicalClosure :=
    fun _ hx => maps.closure T.continuous hx
  rcases hT M.topologicalClosure M.isClosed_topologicalClosure inv with h | h
  · exact (hne (le_bot_iff.mp (M.le_topologicalClosure.trans h.le))).elim
  · exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h

/-- Finite linear combinations of iterates of any nonzero vector are dense.
One cannot generally delete 'linear combinations'. -/
theorem NoMiddle.cyclic (hT : NoMiddle T) {x : H} (hx : x ≠ 0) :
    Dense (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) : Set H) := by
  let V := Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)
  apply hT.dense V
  · exact V.ne_bot_iff.mpr ⟨x, Submodule.subset_span ⟨0, by simp⟩, hx⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    exact Submodule.subset_span ⟨n + 1, by simp only [pow_succ', mul_apply_eq_comp]⟩
  | zero => rw [map_zero]; exact V.zero_mem
  | add y z _ _ iy iz => rw [map_add]; exact V.add_mem iy iz
  | smul a y _ iy => rw [map_smul]; exact V.smul_mem a iy

/-- A nonzero map commuting with T is injective and has dense range.
Use the kernel and the closure of the range separately. -/
theorem NoMiddle.commuting (hT : NoMiddle T) {S : H →L[ℂ] H}
    (hne : S ≠ 0) (hc : ∀ x, S (T x) = T (S x)) :
    Function.Injective S ∧ DenseRange S := by
  have hn : S.toLinearMap ≠ 0 := by
    intro he
    apply hne
    exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun he x)
  constructor
  · have inv : ∀ x ∈ LinearMap.ker S.toLinearMap, T x ∈ LinearMap.ker S.toLinearMap := by
      intro x hx
      change S x = 0 at hx
      change S (T x) = 0
      rw [hc, hx, map_zero]
    rcases hT _ S.isClosed_ker inv with hb | ht
    · exact LinearMap.ker_eq_bot.mp hb
    · exact (hn (LinearMap.ker_eq_top.mp ht)).elim
  · have hr : LinearMap.range S.toLinearMap ≠ ⊥ :=
      mt LinearMap.range_eq_bot.mp hn
    apply hT.dense (LinearMap.range S.toLinearMap) hr
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, hc x⟩

/-- No one-dimensional eigenspace can supply even one nonzero eigenvector. -/
theorem NoMiddle.no_eigenvector (hT : NoMiddle T) (hinf : ¬FiniteDimensional ℂ H)
    {x : H} (hx : x ≠ 0) (c : ℂ) : T x ≠ c • x := by
  intro he
  let V := Submodule.span ℂ ({x} : Set H)
  have v : x ∈ V := Submodule.mem_span_singleton_self x
  have inv : ∀ y ∈ V, T y ∈ V := by
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, he]
    exact V.smul_mem a (V.smul_mem c v)
  rcases hT V V.closed_of_finiteDimensional inv with hb | ht
  · exact hx ((V.eq_bot_iff.mp hb) x v)
  · apply hinf
    apply FiniteDimensional.of_surjective V.subtype
    exact fun y => ⟨⟨y, by rw [ht]; exact Submodule.mem_top⟩, rfl⟩

#print axioms NoMiddle.cyclic
#print axioms NoMiddle.commuting
#print axioms NoMiddle.no_eigenvector

end MathLab
