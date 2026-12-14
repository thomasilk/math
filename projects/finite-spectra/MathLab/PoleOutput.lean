import MathLab.PoleVisible

/-! Specify all readings of a finite displacement over a center. The determinant specifies exactly these readings, even for a noninjective base. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable [CompleteSpace H] {p : ℂ[X]} {L : Multiset ℂ}

theorem coefficients (h : Quasi T) (ho : over T φ x y) (p : ℂ[X]) (h0 : p.eval 0 = 1) :
    assigned T φ x y p ↔
      ∀ j : ℕ, φ (((add T φ y)^j) (x-y)) = -p.coeff (j+1) := by
  obtain ⟨k,hk⟩ := ho.2
  constructor
  · intro hp j
    rw [← assigned.unique_level h hp hk, nil_code hk,neg_neg]
  intro hj
  have he : code (add T φ y) φ (x-y) k = p := by
    ext (_|j)
    · rw [coeff_zero,coeff_zero_eq_eval_zero,h0]
    rw [nil_code hk,hj,neg_neg]
  exact ⟨ho,fun z => by rw [atLevel.factor h ho.1 hk z,he]⟩

theorem full_range (h : Quasi T) (hy : Quasi (add T φ y))
    (p : ℂ[X]) (h0 : p.eval 0 = 1) :
    (∃ x : H, assigned T φ x y p) ↔ available (add T φ y) φ p.natDegree := by
  constructor
  · rintro ⟨x,hx⟩
    have hu := (coefficients h hx.1 p h0).mp hx
    by_cases hz : p.natDegree = 0
    · intro j hj;omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [hk,available_succ]
    refine ⟨x-y,hx.1.2,?_,fun i hi => ?_⟩
    · rw [hu,← show p.natDegree = k+1 from hk,coeff_natDegree]
      exact neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr (norm_ne h0))
    rw [hu,coeff_eq_zero_of_natDegree_lt (by omega),neg_zero]
  intro hr
  obtain ⟨v,hv,he⟩ := read_all hr (fun j => -p.coeff (j+1))
    (by intro j hj;rw [coeff_eq_zero_of_natDegree_lt (by omega),neg_zero])
  have ho : over T φ (v+y) y := ⟨hy,by
    change ends (add T φ y) (v+y-y)
    rw [add_sub_cancel_right]
    exact hv⟩
  exact ⟨_,(coefficients h ho p h0).mpr (by rw [add_sub_cancel_right];exact he)⟩

theorem visible_list (h : Quasi T) (hy : Quasi (add T φ y)) (hL : (0:ℂ) ∉ L) :
    (∃ x : H, over T φ x y ∧ realizes (add T φ x) L) ↔
      available (add T φ y) φ L.card := by
  simp_rw [← index_iff h hL]
  rw [full_range h hy _ (index_zero L),index_degree L hL]

end MathLab.Pole
