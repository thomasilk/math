module

public import MathLab.DepthLevels
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace MathLab.ElPaths
open Module Complex ExpCycle ClosedTuples



variable {x : ℂ}

theorem mem_union : x ∈ iSup rounds ↔ ∃ n, x ∈ rounds n := by
  change x ∈ ((iSup rounds : IntermediateField ℚ ℂ) : Set ℂ) ↔ _
  rw [IntermediateField.coe_iSup_of_directed rounds_mono.directed_le,Set.mem_iUnion]
  rfl

theorem finite_cutoff {ι : Type} (T : Finset ι) (u : ι → ℂ) (h : ∀ i, u i ∈ iSup rounds) :
    ∃ n, ∀ i ∈ T, u i ∈ rounds n := by
  choose f hf using fun i => mem_union.mp (h i)
  obtain ⟨n,hn⟩ := (T.finite_toSet.image f).bddAbove
  exact ⟨n,fun i hi => rounds_mono (hn (Set.mem_image_of_mem _ hi)) (hf i)⟩

/-- Algebraic operations cost no additional round. -/
theorem union_full : Full (iSup rounds) := by
  rintro t ⟨p,hp,he⟩
  let B : IntermediateField ℚ ℂ := iSup rounds
  let u := p.map (algebraMap B ℂ)
  obtain ⟨n,hu⟩ := finite_cutoff u.support (fun i => u.coeff i) (fun i => by
    unfold u
    rw [Polynomial.coeff_map]
    exact (p.coeff i).property)
  have hh : u ∈ Polynomial.lifts (algebraMap (rounds n) ℂ) := by
    apply (Polynomial.lifts_iff_coeff_lifts u).mpr
    intro i
    suffices h : u.coeff i ∈ rounds n from ⟨⟨_,h⟩,rfl⟩
    by_cases hi : i ∈ u.support
    · exact hu i hi
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact zero_mem _
  obtain ⟨q,hq⟩ := hh
  change q.map (algebraMap (rounds n) ℂ) = u at hq
  refine mem_union.mpr ⟨n, rounds_full n _ ⟨q,?_,?_⟩⟩
  · intro h0
    exact Polynomial.map_ne_zero (f := algebraMap B ℂ) hp
      (by change u = 0; rw [← hq,h0,Polynomial.map_zero])
  · rw [Polynomial.aeval_def,← Polynomial.eval_map,hq]
    unfold u
    rw [Polynomial.eval_map,← Polynomial.aeval_def]
    exact he

theorem union_complete : Complete (iSup rounds) := by
  refine ⟨union_full,fun a => ?_⟩
  rw [mem_union,mem_union]
  exact ⟨fun ⟨n,h⟩ => ⟨n+1,exp_stage (input_both h)⟩,
    fun ⟨n,h⟩ => ⟨n+1,inside_stage (log_both h)⟩⟩

theorem below_elementary (n : ℕ) : rounds n ≤ Liouvillian := by
  induction n with
  | zero =>
    exact fun x h => Liouvillian_complete.1 x
      ((mem_algebraicClosure_iff.mp h).extendScalars (algebraMap ℚ Liouvillian).injective)
  | succ n ih =>
    have hh : both (rounds n) ≤ Liouvillian.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro x (h|h)
      · exact ih h
      · exact (Liouvillian_complete.2 x).mpr (ih h)
    intro x hx
    apply Liouvillian_complete.1
    refine extend_alg ?_ (mem_stage.mp hx)
    apply IntermediateField.adjoin_le_iff.mpr
    rintro a (ha|⟨b,hb,rfl⟩)
    · exact hh ha
    · exact (Liouvillian_complete.2 _).mp (hh hb)

theorem some_round : x ∈ Liouvillian ↔ ∃ n, x ∈ rounds n :=
  ⟨fun h => mem_union.mp (Liouvillian_min union_complete h),
    fun ⟨n,h⟩ => below_elementary n h⟩

end MathLab.ElPaths

