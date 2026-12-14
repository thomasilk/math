module

public import MathLab.RecoverTies

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ}
    {P : Space K I} {y : K} {k : ℕ}

theorem is_best (hr : finrank K (fiber s W r y d) = k) :
    wins s W r k (best s W r d) ∧
    ∀ A : Motion K I, wins s W r k A → A = best s W r d := by
  have hk : (best s W r d).rank = k := by rw [← Motion.rank_eq _ y,best_value,hr]
  exact ⟨⟨hk,fun B hb => optimal B (hb.trans hk.symm)⟩,
    fun A ha => unique_motion A (ha.1.trans hk.symm) (ha.2 _ hk)⟩

theorem nonunique (hk : k ≤ Fintype.card I)
    (hm : ¬ ∃ d, finrank K (fiber s W r y d) = k) :
    ∃ A B : Motion K I, wins s W r k A ∧ wins s W r k B ∧ A.plane y ≠ B.plane y := by
  obtain ⟨e,hl,hr⟩ := find_degree s W r y hk
  obtain ⟨A,ha⟩ := winner s W r hk
  obtain ⟨B,hb,hx⟩ := alternative
    (hl.lt_of_ne (fun h => hm ⟨e-1,h⟩)) (hr.lt_of_ne (fun h => hm ⟨e,h.symm⟩)) ha
  exact ⟨B,A,hb,ha,hx⟩

/-- An answer at rank k is unambiguous exactly when k occurs in the
interpolation flag. If skipped, every point admits two different
optimal values, including points at which reports were taken. -/
theorem dichotomy (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K)
    (hk : k ≤ Fintype.card I) :
    (∃ d, finrank K (fiber s W r y d) = k) ↔ ∃! A : Motion K I, wins s W r k A := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨best s W r e,(is_best he).1,(is_best he).2⟩
  rintro ⟨C,_,hc⟩
  by_contra hm
  obtain ⟨A,B,ha,hb,hx⟩ := nonunique hk hm
  exact hx (by rw [hc _ ha,hc _ hb])

theorem optimal_places (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K)
    (hl : finrank K (fiber s W r y (d-1)) ≤ k)
    (hr : k ≤ finrank K (fiber s W r y d))
    (P : Space K I) (hk : finrank K P = k) :
    (∃ A : Motion K I, A.plane y = P ∧ wins s W r k A) ↔
      fiber s W r y (d-1) ≤ P ∧ inside s W r y P d = P := by
  rw [← all_optima]
  refine exists_congr fun A => ?_
  rw [win_formula hl hr]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h =>
    ⟨h.1,by rw [← A.rank_eq y,h.1,hk],h.2⟩⟩

end MathLab.Recovery

