module

public import MathLab.FieldGround
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {s : Set ℂ} {x y : ℂ}

/-- Each element has a finite witness. No exponential closure is imposed on A. -/
def A : IntermediateField ℚ ℂ where
  carrier := {u | ∃ s : Set ℂ, Closed s ∧ IsAlgebraic (base s) u}
  zero_mem' := ⟨∅, Closed.empty, member_alg (zero_mem _)⟩
  one_mem' := ⟨∅, Closed.empty, member_alg (one_mem _)⟩
  add_mem' := by
    rintro u v ⟨s,hs,h⟩ ⟨t,ht,g⟩
    exact ⟨_, hs.union ht, (extend_alg (base_mono Set.subset_union_left) h).add
      (extend_alg (base_mono Set.subset_union_right) g)⟩
  mul_mem' := by
    rintro u v ⟨s,hs,h⟩ ⟨t,ht,g⟩
    exact ⟨_, hs.union ht, (extend_alg (base_mono Set.subset_union_left) h).mul
      (extend_alg (base_mono Set.subset_union_right) g)⟩
  inv_mem' := by
    rintro _ ⟨s,hs,h⟩
    exact ⟨_, hs, h.inv⟩
  algebraMap_mem' := fun r => ⟨∅,Closed.empty,member_alg ((base ∅).algebraMap_mem r)⟩

theorem mem_A : x ∈ A ↔ ∃ s : Set ℂ, Closed s ∧ IsAlgebraic (base s) x := Iff.rfl

theorem elementary_A : Liouvillian ≤ A :=
  fun _ h => ⟨∅, Closed.empty, member_alg (elementary_le ∅ h)⟩

theorem Closed.input_A (hs : Closed s) (h : x ∈ s) : x ∈ A :=
  ⟨_, hs, member_alg (mem_base h)⟩

theorem Closed.output_A (hs : Closed s) (h : x ∈ s) : exp x ∈ A :=
  ⟨_, hs, hs.output _ h⟩

/-- All logarithm branches of nonzero elements stay in A. -/
theorem logarithm_mem (h : exp x ∈ A) : x ∈ A := by
  obtain ⟨s,hs,hh⟩ := h
  exact (hs.insert hh).input_A (Set.mem_insert _ _)

/-- Finite data in A live over one common tuple. -/
theorem collect {ι : Type*} (T : Finset ι) (u : ι → ℂ) (h : ∀ i, u i ∈ A) :
    ∃ s, Closed s ∧ ∀ i ∈ T, IsAlgebraic (base s) (u i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, Closed.empty, by simp⟩
  | @insert a T _ ih =>
    obtain ⟨s,hs,hu⟩ := ih
    obtain ⟨t,ht,hv⟩ := h a
    refine ⟨_, hs.union ht, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact extend_alg (base_mono Set.subset_union_right) hv
    · exact extend_alg (base_mono Set.subset_union_left) (hu _ hi)

theorem collect_all {ι : Type*} [Finite ι] (u : ι → ℂ) (h : ∀ i, u i ∈ A) :
    ∃ s, Closed s ∧ ∀ i, IsAlgebraic (base s) (u i) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨s,hs,h⟩ := collect Finset.univ u h
  exact ⟨s,hs, fun i => h i (Finset.mem_univ _)⟩

/-- One step down a tower through a relative algebraic closure. -/
theorem drop_alg {F : IntermediateField ℚ ℂ} (h : IsAlgebraic (algebraicClosure F ℂ) x) :
    IsAlgebraic F x :=
  (isIntegral_trans (R := F) x h.isIntegral).isAlgebraic

/-- A is relatively algebraically closed in the complex numbers. -/
theorem algebraic_mem (h : IsAlgebraic A x) : x ∈ A := by
  obtain ⟨p,hp,he⟩ := h
  let u := p.map (algebraMap A ℂ)
  obtain ⟨s,hs,hu⟩ := collect u.support (fun i => u.coeff i) (fun i => by
    unfold u
    rw [Polynomial.coeff_map]
    exact (p.coeff i).property)
  let B := algebraicClosure (base s) ℂ
  have hh : u ∈ Polynomial.lifts (algebraMap B ℂ) := by
    apply (Polynomial.lifts_iff_coeff_lifts u).mpr
    intro i
    suffices h : u.coeff i ∈ B from ⟨⟨_,h⟩,rfl⟩
    by_cases hi : i ∈ u.support
    · exact mem_algebraicClosure_iff.mpr (hu i hi)
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact zero_mem _
  obtain ⟨q,hq⟩ := hh
  change q.map (algebraMap (algebraicClosure (base s) ℂ) ℂ) = u at hq
  refine ⟨_,hs,drop_alg ⟨q,?_,?_⟩⟩
  · intro h0
    exact Polynomial.map_ne_zero (f := algebraMap A ℂ) hp
      (by change u = 0; rw [← hq, h0, Polynomial.map_zero])
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq]
    unfold u
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact he

end MathLab.ClosedTuples

