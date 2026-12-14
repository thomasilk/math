import MathLab.PoleBalance

/-! A list uses one zero-chain level per entry. The count includes repetitions and is exact even when the remaining capacity is infinite. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable [CompleteSpace H] {L M : Multiset ℂ}

theorem shift_levels (h : Quasi T) (hin : Function.Injective T) (hy : Quasi (add T φ y))
    (hk : ∀ j, atLevel T φ x y j ↔ k ≤ j) (n : ℕ) :
    room (add T φ x) n ↔ room (add T φ y) (n+k) := by
  induction k generalizing x n with
  | zero =>
    have hh := (hk 0).mpr le_rfl
    rw [atLevel,pow_zero,one_apply_eq_self,sub_eq_zero] at hh
    rw [hh,Nat.add_zero]
  | succ k ih =>
    have hm := (hk (k+1)).mpr le_rfl
    have hn : ¬ Quasi (add T φ x) := by
      intro hx
      have he := collapse h hin hy hx hm
      exact Nat.not_succ_le_zero _ ((hk 0).mp (by simp [he,atLevel]))
    rw [center_iff h] at hn
    push Not at hn
    obtain ⟨a,ha⟩ := hn
    obtain ⟨v,u,s⟩ := strip h ha
    have hv (j : ℕ) : atLevel T φ v y j ↔ k ≤ j := by
      constructor
      · intro hj
        exact Nat.le_of_succ_le_succ ((hk (j+1)).mp (s.up y hj))
      intro hj
      exact s.down y hy ((hk (j+1)).mpr (Nat.succ_le_succ hj))
    rw [s.zero_levels hin,ih hv (n+1),show n+1+k=n+(k+1) by omega]

theorem balance (h : Quasi T) (hin : Function.Injective T)
    (ho : over T φ x y) (hL : (0:ℂ) ∉ L) (hr : realizes (add T φ x) L) (n : ℕ) :
    Module.finrank ℂ (null (add T φ y) (n+L.card)) =
      Module.finrank ℂ (null (add T φ x) n) + L.card := by
  have he := shift_levels h hin ho.1 (level_count h hin ho hL hr)
  have hc : room (add T φ y) L.card := by
    simpa only [zero_add] using (he 0).mp (by intro j hj;omega)
  apply eq_of_forall_le_iff
  intro k
  rcases le_or_gt k L.card with hk | hk
  · rw [dim_iff hin]
    exact iff_of_true ⟨by omega,room_short hc hk⟩ (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk.le
  rw [show k = j + L.card by omega,dim_iff hin,← he, Nat.add_le_add_iff_right,
    Nat.add_le_add_iff_right,dim_iff hin]

theorem possible (h : Quasi T) (hin : Function.Injective T)
    (hy : Quasi (add T φ y)) (hM : (0:ℂ) ∉ M) :
    (∃ v : H, over T φ v y ∧ realizes (add T φ v) M) ↔ room (add T φ y) M.card := by
  constructor
  · rintro ⟨v,ho,hr⟩
    have he := level_count h hin ho hM hr
    apply room_of ((he _).mpr le_rfl)
    exact fun j hj hh => hj.not_ge ((he j).mp hh)
  exact fun hr => ((at_center h hin hy hM).mpr hr).exists

theorem replace_iff (h : Quasi T) (hin : Function.Injective T) (ho : over T φ x y)
    (hL : (0:ℂ) ∉ L) (hr : realizes (add T φ x) L) (hM : (0:ℂ) ∉ M) :
    (∃ v : H, over T φ v y ∧ realizes (add T φ v) M) ↔
      room (add T φ x) (M.card - L.card) := by
  rw [possible h hin ho.1 hM]
  have he := shift_levels h hin ho.1 (level_count h hin ho hL hr)
  rcases le_or_gt L.card M.card with hle | hlt
  · rw [he,Nat.sub_add_cancel hle]
  have hc : room (add T φ y) L.card := by
    simpa only [zero_add] using (he 0).mp (by intro j hj;omega)
  exact iff_of_true (room_short hc hlt.le) (by intro j hj;omega)

end MathLab.Pole
