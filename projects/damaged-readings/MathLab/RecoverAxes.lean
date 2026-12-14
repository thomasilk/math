module

public import MathLab.RecoverAnswers

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

/-- A report that keeps precisely the coordinates in A. -/
def axes (K : Type) [Field K] (A : Finset I) : Space K I where
  carrier := {v | ∀ i ∉ A, v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  smul_mem' := by
    intro c v hv i hi
    rw [Pi.smul_apply,hv i hi,smul_zero]

def axisData (K : Type) [Field K] (G : K → Finset I) : Reports K I :=
  fun a => axes K (G a)

variable {s : Finset K} {G : K → Finset I} {r : I → ℤ} {d : ℤ} {y : K} {A B : Finset I}

omit [Fintype I] in
theorem mem_axes {v : I → K} : v ∈ axes K A ↔ ∀ i ∉ A, v i = 0 := Iff.rfl

omit [Fintype I] in
theorem axes_mono (K : Type) [Field K] : Monotone (axes K (I := I)) := by
  intro A B hab x hx i hi
  exact hx i (fun a => hi (hab a))

omit [Fintype I] in
theorem axes_inj (K : Type) [Field K] : Injective (axes K (I := I)) := by
  have sub (A B : Finset I) (h : axes K A = axes K B) : A ⊆ B := by
    intro i hi
    by_contra hh
    let x : I → K := fun j => if j = i then 1 else 0
    have hm : x ∈ axes K A := fun j hj => ite_eq_right (fun he : j = i => hj (he.symm ▸ hi))
    rw [h] at hm
    simpa [x] using hm i hh
  intro A B h
  exact Subset.antisymm (sub A B h) (sub B A h.symm)

omit [Fintype I] in
def restrict (K : Type) [Field K] (A : Finset I) : axes K A ≃ₗ[K] (A → K) where
  toFun v i := v.val i
  invFun w := ⟨fun i => if h : i ∈ A then w ⟨i,h⟩ else 0,
    fun i hi => dite_eq_right hi⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    change (if h : i ∈ A then _ else _) = _
    split
    · rfl
    · next h => exact (v.property i h).symm
  right_inv w := by
    funext i
    exact dite_eq_left i.property

omit [Fintype I] in
theorem axes_rank (K : Type) [Field K] (A : Finset I) :
    finrank K (axes K A) = A.card := by
  rw [(restrict K A).finrank_eq,finrank_pi,Fintype.card_coe]

def misses (s : Finset K) (G : K → Finset I) (i : I) := s.filter fun a => i ∉ G a

omit [Fintype I] in
theorem observed_upper {f : Curve K I} (h : f ∈ fits s (axisData K G) r d)
    (i : I) (hd : d+r i < (misses s G i).card) : f i = 0 := by
  by_contra hn
  obtain ⟨hf,hw⟩ := mem_fits.mp h
  have hg := (hf i).resolve_left hn
  exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (f i) (misses s G i)
    (fun a ha => hw a (mem_filter.mp ha).1 i (mem_filter.mp ha).2) (by omega))

/-- Each missing coordinate at a sample costs one degree. The conclusion
holds at every target, including the damaged sites themselves. -/
theorem diagonal (s : Finset K) (y : K) (G : K → Finset I) (r : I → ℤ) (d : ℤ) :
    fiber s (axisData K G) r y d =
      axes K (univ.filter fun i => ((misses s G i).card:ℤ) ≤ d+r i) := by
  apply le_antisymm
  · unfold fiber
    apply sup_le
    · rintro _ ⟨f,hf,rfl⟩ i hi
      have hl : d+r i < (misses s G i).card :=
        lt_of_not_ge (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩))
      simp [observed_upper hf i hl]
    · rintro _ ⟨f,hf,rfl⟩ i hi
      have hl : d+r i < (misses s G i).card :=
        lt_of_not_ge (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩))
      have hh : misses (s.erase y) G i = (misses s G i).erase y := by
        ext a; simp only [misses,mem_filter,mem_erase,and_assoc]
      have hm : (misses s G i).card ≤ (misses (s.erase y) G i).card + 1 := by
        rw [hh]
        by_cases hy : y ∈ misses s G i
        · exact le_of_eq (card_erase_add_one hy).symm
        · rw [erase_eq_of_notMem hy]
          omega
      have he : f i = 0 := observed_upper hf i (by omega)
      simp [he]
  · intro x hx
    rw [← all_answers]
    let row (i j : I) : K := if i = j then x i else 0
    have he : ∑ i, row i = x := by ext j; simp [sum_apply,row]
    rw [← he]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : x i = 0
    · have hrow : row i = 0 := by ext j; simp [row,hi]
      rw [hrow]
      exact Submodule.zero_mem _
    have hg : ((misses s G i).card:ℤ) ≤ d+r i :=
      (mem_filter.mp (by_contra fun hh => hi (hx i hh))).2
    let f := fun j => C (row i j)
    have hev (a : K) : atPoint a f = row i := by ext j; simp [f]
    have hb : bad s (axisData K G) f ⊆ misses s G i := by
      intro a ha
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      rw [hev] at h₂
      exact mem_filter.mpr ⟨h₁,fun hw => h₂ (fun j hj => ite_eq_right
        (show i ≠ j from fun e => hj (e ▸ hw)))⟩
    apply Submodule.subset_span
    refine ⟨f,?_,hev y⟩
    intro j
    by_cases hij : i = j
    · subst j
      right
      rw [show f i = C (row i i) from rfl,natDegree_C]
      have := card_le_card hb
      omega
    · left
      simp [f,row,hij]

end MathLab.Recovery


