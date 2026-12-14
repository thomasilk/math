module

public import MathLab.OuterSingle
public import MathLab.OuterGround

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {K : IntermediateField ℚ ℂ} {M : Submodule ℚ ℂ}

def value (i : roots × Bool) : ℂ := if i.2 then i.1.val else exp i.1.val

def sample (x : ℂ) : Delta →ₗ[ℂ] ℂ where
  toFun d := d x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Make one prescribed entry move while holding a finite set of
other entries still, including its partner when present. -/
theorem move_one (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (hK : ∀ x ∈ roots, x ∉ K) (T : Set (roots × Bool)) (ht : T.Finite)
    (i : T) (v : ℂ) :
    ∃ d : Delta, K ≤ constants d ∧ d (value i.val) = v ∧
      ∀ j : T, j ≠ i → d (value j.val) = 0 := by
  classical
  let u (i : roots × Bool) := i.1.val
  let S := (ht.image u).toFinset.erase (u i.val)
  have hs (y : ℂ) (hy : y ∈ S) : y ∈ roots := by
    obtain ⟨k,_,rfl⟩ := (ht.image u).mem_toFinset.mp (Finset.mem_of_mem_erase hy)
    exact k.1.property
  obtain ⟨J,N,le,r',hj,h,away⟩ := separate hd r hk hK S hs
  have hu : u i.val ∈ roots := i.val.1.property
  have hn : u i.val ∉ J := away _ hu (Finset.notMem_erase _ _)
  obtain ⟨p⟩ := hu
  obtain ⟨d,h0,h1⟩ := (p.readings hd r' hj hn).1 (if i.val.2 then v else 0)
    (if i.val.2 then 0 else v)
  refine ⟨d.val,le.trans d.property,?_,?_⟩
  · change d.val (if i.val.2 then u i.val else exp (u i.val)) = v
    cases e : i.val.2 with
    | true => simpa [e] using h0
    | false => simpa [e] using h1
  · intro j hji
    change d.val (if j.val.2 then u j.val else exp (u j.val)) = 0
    by_cases hy : u j.val = u i.val
    · have hne : j.val.2 ≠ i.val.2 := fun hb => hji
        (Subtype.ext (Prod.ext (Subtype.ext hy) hb))
      rw [hy]
      cases e : i.val.2 <;> cases e' : j.val.2 <;> simp_all only [Bool.false_eq_true,
        ite_true,ite_false,not_true_eq_false,ne_eq,not_false_eq_true]
    · have hm : u j.val ∈ S := Finset.mem_erase.mpr ⟨hy,(ht.image u).mem_toFinset.mpr
        (Set.mem_image_of_mem _ j.property)⟩
      obtain ⟨hh,he⟩ := h _ hm
      exact still_apply d (by split <;> assumption)

/-- The complete two-column family of solutions and their exponentials. -/
theorem family (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (hK : ∀ x ∈ roots, x ∉ K) : AlgebraicIndependent K value := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T ht
  let := ht.fintype
  apply Free.independent
  intro B v
  choose d hd0 hd1 hd2 using fun i : T => move_one hd r hk hK T ht i (v i)
  refine ⟨∑ i, d i,?_,?_⟩
  · intro a _
    change sample (a : ℂ) (∑ i, d i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => hd0 i a.property)
  · intro i
    change sample (value i.val) (∑ j, d j) = v i
    rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact hd1 i
    · intro j _ hji
      exact hd2 j i (Ne.symm hji)

theorem all (hd : Discrepancy) : AlgebraicIndependent L value := by
  apply family hd (L_rigid hd) tower_full
  rintro x ⟨p⟩
  exact p.outside_L hd

end MathLab.Outer

