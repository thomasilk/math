module

public import MathLab.CycleNormalize

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

open Polynomial

variable {x y : ℂ} {p : Polynomial Numbers}

/-- All nonzero roots of any equation exp x = P(x) with algebraic
coefficients and one common degree, across all such polynomials. -/
def rootsOfDegree (d : ℕ) : Set ℂ := {x | x ≠ 0 ∧ ∃ p : Polynomial Numbers,
  p.natDegree = d ∧ exp x = aeval x p}

theorem roots_independent (hd : Discrepancy) {d : ℕ} (hn : d ≠ 0) :
    AlgebraicIndependent Liouvillian (fun i : rootsOfDegree d => (i : ℂ)) := by
  have hu : ∀ i : rootsOfDegree d, (i : ℂ) ∈ universePoints := by
    intro i
    obtain ⟨hx,p,hp,h⟩ := i.property
    exact (Coupled.of_poly hx (hp ▸ hn) h).member
  apply (classification hd hu).mpr
  intro i j hij hm
  obtain ⟨hx,p,hp,h⟩ := i.property
  obtain ⟨hy,q,hq,k⟩ := j.property
  have he := degree_test hd (hu i) (hu j) h k hx hy (hp ▸ hn) (hq ▸ hn) hm
  rw [hp,hq] at he
  exact hij (Subtype.ext (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn) he))

theorem normalized_root (hx : x ≠ 0) (hp : p.natDegree ≠ 0) (he : exp x = aeval x p) :
    x / p.natDegree ∈ normalized :=
  let ht := (Coupled.of_poly hx hp he).member
  normalize ht ht hp he

theorem two_cycle {q : Polynomial Numbers} (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : p.natDegree ≠ 0) (hq : q.natDegree ≠ 0)
    (h : exp x = aeval y p) (k : exp y = aeval x q) :
    x ∈ universePoints ∧ y ∈ universePoints := by
  have e := Edge.of_poly hx hy hp h
  have f := Edge.of_poly hy hx hq k
  have hs : Diagram {x,y} := by
    refine ⟨(Set.finite_singleton y).insert x,?_,?_⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      exact fun _ ht => ht.elim (fun h => ⟨y,Or.inr rfl,h.symm ▸ e⟩)
        (fun h => ⟨x,Or.inl rfl,h.symm ▸ f⟩)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      exact fun _ ht => ht.elim (fun h => ⟨y,Or.inr rfl,h.symm ▸ f⟩)
        (fun h => ⟨x,Or.inl rfl,h.symm ▸ e⟩)
  exact ⟨⟨{x,y},hs,Set.mem_insert _ _⟩,⟨{x,y},hs,Set.mem_insert_of_mem _ rfl⟩⟩

/-- Two different roots in a common-degree cycle cannot satisfy any
polynomial equation with Liouvillian coefficients. -/
theorem two_independent (hd : Discrepancy) {q : Polynomial Numbers}
    (hx : x ≠ 0) (hy : y ≠ 0) (hn : x ≠ y)
    (hp : p.natDegree ≠ 0) (hq : q.natDegree = p.natDegree)
    (h : exp x = aeval y p) (k : exp y = aeval x q) :
    AlgebraicIndependent Liouvillian (fun i : ({x,y} : Set ℂ) => (i : ℂ)) := by
  have hq' := hq.trans_ne hp
  obtain ⟨hu,hv⟩ := two_cycle hx hy hp hq' h k
  have hh : ∀ i : ({x,y} : Set ℂ), (i : ℂ) ∈ universePoints := by
    rintro ⟨i,hi⟩
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact hu
    · rw [Set.mem_singleton_iff] at hi
      subst i
      exact hv
  have hd' : x ∉ direction y := by
    intro hm
    have he := degree_test hd hv hu h k hx hy hp hq' hm
    rw [hq] at he
    exact hn (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp) he)
  apply (classification hd hh).mpr
  rintro ⟨i,hi⟩ ⟨j,hj⟩ hij hm
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact hij rfl
  · exact hd' hm
  · have he := direction_eq hy hm
    exact hd' (he.symm ▸ mem_direction _)
  · exact hij rfl

end MathLab.ExpCycle

