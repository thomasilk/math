module

public import MathLab.CycleVariation

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

variable {ι : Type} {z a v : ι → ℂ} {s : Equiv.Perm ι}

theorem shift_injective (ha : ∀ i, Tangent (z i) (z (s i)) (a i)) :
    Function.Injective (shift s a) := by
  intro v w h
  funext i
  obtain ⟨j,rfl⟩ := s.surjective i
  exact mul_left_cancel₀ (ha j).nz (congrFun h j)

section
variable [Finite ι] (h : Flexible z) (ha : ∀ i, Tangent (z i) (z (s i)) (a i))
include h ha

theorem Flexible.preimage (hv : v ∈ values z) :
    ∃ w ∈ values z, shift s a w = v := by
  have he : (values z).map (shift s a) = values z := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro w ⟨u,hu,rfl⟩
      exact h.shift_mem ha hu
    · exact (Submodule.equivMapOfInjective _ (shift_injective ha) (values z)).finrank_eq.le
  exact show v ∈ (values z).map (shift s a) by rw [he]; exact hv

omit [Finite ι] in
/-- Differentiate a shifted assignment and subtract the shifted derivative.
This leaves the derivative of the weights alone. -/
theorem Flexible.vary (hv : v ∈ values z) (d : Delta) :
    shift s (d ∘ a) v ∈ values z := by
  have he : shift s (d ∘ a) v = (d ∘ (shift s a v)) - shift s a (d ∘ v) := by
    funext i
    simp only [shift_apply, Pi.sub_apply, Function.comp_apply, d.leibniz, smul_eq_mul]
    ring
  rw [he]
  exact (values z).sub_mem (h.derive (h.shift_mem ha hv) d) (h.shift_mem ha (h.derive hv d))

variable (he : ∀ i, Edge (z i) (z (s i))) (hl : DifferentLines z)
include he hl

/-- Kill one more coordinate. Previously killed coordinates stay zero. -/
theorem Flexible.remove {i j : ι} (hij : i ≠ j) (hv : v ∈ values z) (hi : v i ≠ 0) :
    ∃ u ∈ values z, u i ≠ 0 ∧ u j = 0 ∧ ∀ t, v t = 0 → u t = 0 := by
  obtain ⟨w, hw, rfl⟩ := h.preimage ha hv
  obtain ⟨d, hi', hj'⟩ := h.separate (s i) (s j) (hl _ _ (s.injective.ne hij))
  obtain ⟨e, hε⟩ := h.dilate
  have hm := (ha i).moves (he i) d hi'
  have hn := (ha j).still e (by rw [hε]; exact (he j).target) d hj'
  refine ⟨shift s (d ∘ a) w, h.vary ha hw d, mul_ne_zero hm ?_, ?_, ?_⟩
  · intro h0
    exact hi (by rw [shift_apply, h0, mul_zero])
  · rw [shift_apply, Function.comp_apply, hn, zero_mul]
  · intro t h0
    rw [shift_apply] at h0
    rw [shift_apply, (mul_eq_zero.mp h0).resolve_left (ha t).nz, mul_zero]

/-- Separate one input from any finite list of the other inputs. -/
theorem Flexible.isolate (i : ι) (T : Finset ι) (hi : i ∉ T) :
    ∃ v ∈ values z, v i ≠ 0 ∧ ∀ j ∈ T, v j = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨z, h (AddMonoidHom.id ℂ), (he i).source, by simp⟩
  | @insert j T hj ih =>
    rw [Finset.mem_insert, not_or] at hi
    obtain ⟨v,hv,hn,ht⟩ := ih hi.2
    obtain ⟨u,hu,hu',hz,hp⟩ := h.remove ha he hl hi.1 hv hn
    refine ⟨u,hu,hu',?_⟩
    intro t h'
    rcases Finset.mem_insert.mp h' with rfl | hh
    · exact hz
    · exact hp t (ht t hh)

theorem Flexible.everywhere (w : ι → ℂ) : w ∈ values z := by
  classical
  let := Fintype.ofFinite ι
  let u := fun i j => if i = j then w i else (0 : ℂ)
  have hu : ∀ i, u i ∈ values z := by
    intro i
    obtain ⟨v,hv,hi,ht⟩ := h.isolate ha he hl i (Finset.univ.erase i) (Finset.notMem_erase _ _)
    have h' : u i = (w i / v i) • v := by
      funext j
      dsimp [u]
      by_cases hj : i = j
      · subst j
        simp [div_mul_cancel₀ _ hi]
      · simp [hj,ht _ (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩)]
    rw [h']
    exact (values z).smul_mem _ hv
  have hu' : w = ∑ i, u i := by
    funext j
    rw [Finset.sum_apply]
    exact (Fintype.sum_ite_eq' j w).symm
  rw [hu']
  exact (values z).sum_mem fun i _ => hu i

end

theorem finite_edges [Finite ι] (hd : Discrepancy) (he : ∀ i, Edge (z i) (z (s i)))
    (hl : DifferentLines z) : AlgebraicIndependent Liouvillian z := by
  classical
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i => (he i).tangent)
  have h := flexible_of_edges (z := z) (s := s) hd he
  let c : Coordinates z := {
    transform := (LinearMap.id : Module.End ℂ (ι → ℂ)) - shift s a
    formula := shift_formula ha
    full := h.everywhere ha he hl
    onto := by
      rw [sub_sub_cancel]
      exact LinearMap.surjective_of_injective (shift_injective ha) }
  exact c.independent hd

end MathLab.ExpCycle

