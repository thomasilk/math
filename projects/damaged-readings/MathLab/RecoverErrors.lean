module

public import MathLab.RecoverDual

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s t : Finset K} {W : Reports K I} {U V : Space K I}
  {r : I → ℤ} {u v d : ℤ} {y : K}

/-- The positions missed by this particular polynomial vector. -/
def bad (s : Finset K) (W : Reports K I) (f : Curve K I) : Finset K :=
  s.filter fun z => atPoint z f ∉ W z

/-- Cost includes a unit for each failed report. Different vectors may fail
on different sets. No common set of undamaged positions is required. -/
def affordable (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) (f : Curve K I) :=
  ∀ i, within (f i) (d - (bad s W f).card + r i)

def locator (t : Finset K) : K[X] := ∏ a ∈ t, (X - C a)

theorem locator_bound (t : Finset K) : within (locator t) t.card := by
  right
  unfold locator
  rw [natDegree_prod _ _ (fun a _ => X_sub_C_ne_zero a)]
  simp

theorem locator_ne (h : y ∉ t) : (locator t).eval y ≠ 0 := by
  rw [locator,eval_prod,prod_ne_zero_iff]
  intro a ha
  simp [sub_ne_zero.mpr (show y ≠ a from fun e => h (e.symm ▸ ha))]

theorem locator_zero (h : y ∈ t) : (locator t).eval y = 0 := by
  rw [locator,eval_prod]
  exact prod_eq_zero h (by simp)

omit [Fintype I] in
theorem scale (p : K[X]) (x : K) (f : Curve K I) :
    atPoint x (fun i => p * f i) = p.eval x • atPoint x f := by
  ext i
  simp

omit [Fintype I] in
theorem repair {f : Curve K I} (h : y ∉ bad s W f) (hf : affordable s W r d f) :
    atPoint y f ∈ window s W r y d := by
  let t := bad s W f
  have ht : y ∉ t := h
  refine ((window s W r y d).smul_mem_iff (locator_ne ht)).mp ?_
  refine mem_window.mpr ⟨fun i => locator t * f i,?_,?_,scale _ _ _⟩
  · intro i
    exact ((locator_bound t).mul (hf i)).mono (by unfold t; omega)
  · intro x hx
    rw [scale]
    by_cases he : atPoint x f ∈ W x
    · exact (W x).smul_mem _ he
    · rw [locator_zero (show x ∈ t from mem_filter.mpr ⟨hx,he⟩),zero_smul]
      exact (W x).zero_mem

omit [Fintype I] in
/-- The robust question with an unknown exceptional set is equivalent to
a plain interpolation problem consisting entirely of linear equations. -/
theorem budget (h : y ∉ s) {x : I → K} :
    x ∈ window s W r y d ↔ ∃ f : Curve K I, affordable s W r d f ∧ atPoint y f = x := by
  constructor
  · intro hx
    obtain ⟨f,hf,hw,eq⟩ := mem_window.mp hx
    have he : bad s W f = ∅ := by
      rw [bad, filter_eq_empty_iff]
      exact fun a ha h' => h' (hw a ha)
    refine ⟨f,?_,eq⟩
    intro i
    rw [he,card_empty,Nat.cast_zero,sub_zero]
    exact hf i
  · rintro ⟨f,hf,rfl⟩
    exact repair (fun hy => h (mem_filter.mp hy).1) hf


/-- Positions where a vector can be realized directly at the given cost. -/
def offered (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) : Set (I → K) :=
  {x | ∃ f : Curve K I, affordable s W r d f ∧ atPoint y f = x}

omit [Fintype I] in
theorem alternatives (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ)
    (x : I → K) :
    x ∈ offered s W r y d ↔ x ∈ window s W r y d ∨ x ∈ window (s.erase y) W r y (d-1) := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    by_cases h : y ∈ bad s W f
    · right
      have he : bad (s.erase y) W f = (bad s W f).erase y := by
        ext z
        simp only [bad,mem_filter,mem_erase,and_assoc]
      rw [budget (notMem_erase y s)]
      refine ⟨f,?_,rfl⟩
      intro i
      rw [he]
      exact (hf i).mono (by have := card_erase_add_one h; omega)
    · left
      exact repair h hf
  · rintro (hw|hw)
    · obtain ⟨f,hf,hg,eq⟩ := mem_window.mp hw
      have he : bad s W f = ∅ := filter_eq_empty_iff.mpr fun a ha h' => h' (hg a ha)
      refine ⟨f,?_,eq⟩
      intro i
      rw [he,card_empty,Nat.cast_zero,sub_zero]
      exact hf i
    · obtain ⟨f,hf,hg,eq⟩ := mem_window.mp hw
      have he : bad s W f ⊆ {y} := by
        intro z hz
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
        rw [mem_singleton]
        exact by_contra fun hn => h₂ (hg z (mem_erase.mpr ⟨hn,h₁⟩))
      have hn := card_le_card he
      rw [card_singleton] at hn
      exact ⟨f,fun i => (hf i).mono (by omega),eq⟩

omit [Fintype I] in
/-- At a sampled point individual answers can form a union of two spaces.
The space they generate is exactly the corrected fiber. -/
theorem all_answers (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) :
    Submodule.span K (offered s W r y d) = fiber s W r y d := by
  have he : offered s W r y d = (window s W r y d : Set (I → K)) ∪
      (window (s.erase y) W r y (d-1) : Set (I → K)) :=
    Set.ext (alternatives s W r y d)
  rw [he,Submodule.span_union,Submodule.span_eq,Submodule.span_eq]
  rfl

end MathLab.Recovery


