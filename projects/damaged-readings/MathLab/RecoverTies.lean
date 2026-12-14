module

public import MathLab.RecoverEvery

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ}
    {P : Space K I} {y : K} {k : ℕ}

/-- Optimality among all motions of the same rank. -/
def wins (s : Finset K) (W : Reports K I) (r : I → ℤ) (k : ℕ) (A : Motion K I) :=
  A.rank = k ∧ ∀ B : Motion K I, B.rank = k → A.price s W r ≤ B.price s W r

theorem find_degree (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K)
    (hk : k ≤ Fintype.card I) :
    ∃ d : ℤ, finrank K (fiber s W r y (d-1)) ≤ k ∧ k ≤ finrank K (fiber s W r y d) := by
  obtain ⟨m,_,hm,_,_⟩ := expand s r 0
  let R (n : ℕ) := k ≤ finrank K (fiber s W r y (n-m))
  have htop : ∃ n, R n := by
    refine ⟨width s m,?_⟩
    unfold R
    rw [finish_full hm,finrank_top,finrank_pi]
    exact hk
  refine ⟨(Nat.find htop:ℤ)-m,?_,Nat.find_spec htop⟩
  cases he : Nat.find htop with
  | zero =>
    rw [show ((0:ℕ):ℤ)-m-1 = -(m:ℤ)-1 by omega,start_zero hm,finrank_bot]
    exact Nat.zero_le _
  | succ n =>
    have hb := Nat.find_min htop (show n < Nat.find htop from by omega)
    unfold R at hb
    rw [show ((n.succ:ℕ):ℤ)-m-1 = n-m by omega]
    exact (lt_of_not_ge hb).le

theorem win_formula (hl : finrank K (fiber s W r y (d-1)) ≤ k)
    (hr : k ≤ finrank K (fiber s W r y d)) (A : Motion K I) :
    wins s W r k A ↔ A.rank = k ∧ A.price s W r = floorPrice s W r d A.rank := by
  constructor
  · rintro ⟨ha,hw⟩
    obtain ⟨B,_,hb,hc⟩ := every_rank (generated_fiber s W r y d)
      (fiber_mono s W r y (by omega)) hl hr
    have ht := hw B hb
    rw [hc,hb,← ha] at ht
    exact ⟨ha,le_antisymm ht (floor_bound _ _ _ _ _)⟩
  rintro ⟨ha,hp⟩
  exact ⟨ha,fun B hb => by rw [hp,ha,← hb]; exact floor_bound _ _ _ _ _⟩

theorem winner (s : Finset K) (W : Reports K I) (r : I → ℤ) (hk : k ≤ Fintype.card I) :
    ∃ A : Motion K I, wins s W r k A := by
  obtain ⟨d,hl,hr⟩ := find_degree s W r 0 hk
  obtain ⟨B,_,hb,hc⟩ := every_rank (generated_fiber s W r 0 d) (fiber_mono _ _ _ _ (by omega)) hl hr
  exact ⟨B,(win_formula hl hr B).mpr ⟨hb,hc⟩⟩

/-- Even with no spare points, a skipped rank admits an optimal answer
different at the chosen point from any given optimal answer. -/
theorem alternative (hl : finrank K (fiber s W r y (d-1)) < k)
    (hr : k < finrank K (fiber s W r y d)) {A : Motion K I} (ha : wins s W r k A) :
    ∃ B : Motion K I, wins s W r k B ∧ B.plane y ≠ A.plane y := by
  let G := fiber s W r y d
  have hg := generated_fiber s W r y d
  have hx : ∃ x ∈ G, x ∈ offered s W r y d ∧ x ∉ A.plane y := by
    by_contra! h0
    have hl' : G ≤ A.plane y := by
      show fiber s W r y d ≤ _
      rw [← hg,generators]
      exact Submodule.span_le.mpr fun x h => h0 x h.1 h.2
    have ht := Submodule.finrank_mono hl'
    rw [A.rank_eq,ha.1] at ht
    exact hr.not_ge ht
  obtain ⟨x,hG,hx,hno⟩ := hx
  let C := best s W r (d-1)
  have hC : C.plane y = fiber s W r y (d-1) := best_value _ _ _ _ _
  have he := ((win_formula hl.le hr.le A).mp ha).2
  have hn : x ∉ C.plane y := fun hv => hno ((between A he.le y).1 (hC.le hv))
  obtain ⟨E,hE,hk,hp⟩ := add_direction hn hx
  have hh : E.price s W r = floorPrice s W r d E.rank := by
    apply le_antisymm _ (floor_bound _ _ _ _ _)
    have hb : C.price s W r = floorPrice s W r d C.rank := low_price _ _ _ _
    rw [hb] at hp
    rw [hk,floorPrice,Nat.cast_succ,add_mul,one_mul]
    unfold floorPrice at hp
    omega
  have hle : E.plane y ≤ G := by
    rw [hE,hC]
    exact sup_le (fiber_mono _ _ _ _ (by omega)) ((Submodule.span_singleton_le_iff_mem _ _).mpr hG)
  have hk' : E.rank ≤ k := by rw [hk,← C.rank_eq y,hC]; exact hl
  obtain ⟨B,hb,_,hb',hc⟩ := grow_best hg hle hh hk' hr.le
  refine ⟨B,(win_formula hl.le hr.le B).mpr ⟨hb',hc⟩,fun he' => hno ?_⟩
  rw [← he']
  apply hb
  rw [hE]
  exact on_line _ _

end MathLab.Recovery

