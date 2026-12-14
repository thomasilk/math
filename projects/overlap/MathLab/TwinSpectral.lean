module

public import MathLab.TwinRelation

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- Distinct input classes can be separated by rational readings. -/
theorem separating_rate (r : Rigid M K) (hd : Discrepancy)
    (hu : ∀ i, u i ∈ up K) (T : Finset I) {i j : I} (hne : u i - u j ∉ M) :
    ∃ (d : Delta) (g : I → ℚ), (∀ a ∈ K, d a = 0) ∧
      (∀ k ∈ T, d (exp (u k)) = (g k : ℂ) * exp (u k)) ∧ g i ≠ g j := by
  obtain ⟨f,hf,h0⟩ := Submodule.exists_le_ker_of_notMem hne
  let _ : Finite (↑T : Set I) := T.finite_toSet
  obtain ⟨n,hn⟩ := bounded_height (height_mono K)
    (u := fun k : (↑T : Set I) => u k) (fun k => hu _)
  obtain ⟨d,hk,he⟩ := upward r hd ((Algebra.linearMap ℚ ℂ).comp f).toAddMonoidHom
    (fun z hz => by rw [LinearMap.toAddMonoidHom_coe,LinearMap.comp_apply,
      LinearMap.mem_ker.mp (h0 hz), map_zero]) n
  refine ⟨d,fun i => f (u i),hk,fun k h => ?_,?_⟩
  · exact (div_eq_iff (exp_ne_zero _)).mp (he _ (hn ⟨k,h⟩))
  · exact fun h => hf ((map_sub _ _ _).trans (sub_eq_zero.mpr h))

/-- Distinct input classes have linearly independent exponentials.
Differentiate and subtract to shorten any proposed finite relation. -/
theorem distinct_exp (r : Rigid M K) (hd : Discrepancy)
    (hu : ∀ i, u i ∈ up K) (hin : ∀ i j, u i - u j ∈ M → i = j) :
    LinearIndependent K (exp ∘ u) := by
  apply lin_iff.mpr
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T hkt ih =>
    intro a ha he
    have hz (i : I) (hi : i ∈ T) : a i = 0 := by
      obtain ⟨d,g,hk,hg,hne⟩ := separating_rate r hd hu (insert k T)
        (i := i) (j := k) (fun e => hkt ((hin i k e) ▸ hi))
      let b (j : I) := ((g j : ℂ) - g k) * a j
      have hb (j : I) (hj : j ∈ T) : b j ∈ K :=
        K.mul_mem (K.sub_mem (SubfieldClass.ratCast_mem _ _) (SubfieldClass.ratCast_mem _ _))
          (ha _ (Finset.mem_insert_of_mem hj))
      have hh : ∑ j ∈ insert k T, b j * (exp ∘ u) j = 0 := by
        have h := congrArg d he
        rw [map_sum,map_zero] at h
        calc
          _ = ∑ j ∈ insert k T, (d (a j * (exp ∘ u) j) - (g k : ℂ) * (a j * (exp ∘ u) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Function.comp_apply,d.leibniz (a j) (exp (u j)),hg _ hj,
              hk _ (ha _ hj),smul_zero,add_zero,smul_eq_mul]
            unfold b
            ring
          _ = 0 := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,h,he,mul_zero,sub_zero]
      rw [Finset.sum_insert hkt,show b k = 0 by simp [b],zero_mul,zero_add] at hh
      have hk0 : (g i : ℂ) - g k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      exact (mul_eq_zero.mp (ih b hb hh _ hi)).resolve_left hk0
    rw [Finset.sum_insert hkt,Finset.sum_eq_zero (fun i hi => by rw [hz i hi,zero_mul]),
      add_zero] at he
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (mul_eq_zero.mp he).resolve_right (exp_ne_zero _)
    · exact hz i hi

end MathLab.Towers

