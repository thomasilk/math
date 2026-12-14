import MathLab.PoleCost
import MathLab.PoleFreedom
import Mathlib.Data.Nat.Find

/-! Count all permissible finite lists by a single test on the current zero chains. Only a fixed operator and a fixed measurement are used. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def detects (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (d : ℕ) : Prop :=
  d = 0 ∨ ∃ u : H, ends S u ∧ φ ((S^(d-1)) u) ≠ 0

theorem single_test (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (n : ℕ) :
    available S φ n ↔ detects S φ n := by
  classical
  cases n with
  | zero => exact iff_of_true (by intro j hj;omega) (Or.inl rfl)
  | succ n =>
    rw [available_succ]
    constructor
    · rintro ⟨v,hv,hn,_⟩
      exact Or.inr ⟨v,hv,hn⟩
    rintro (hz|⟨v,⟨k,hk⟩,hn⟩)
    · omega
    let P : ℕ → Prop := fun i => φ ((S^i) v) ≠ 0
    have hu : P n := hn
    have hn' : n ≤ k := by
      by_contra! h
      exact hu (by rw [lift_kill hk h.le,map_zero])
    let j := Nat.findGreatest P k
    have hj : last S φ v j := by
      refine ⟨⟨k,hk⟩, Nat.findGreatest_spec hn' hu,?_⟩
      intro i hi
      rcases le_or_gt i k with h | h
      · exact not_ne_iff.mp (Nat.findGreatest_is_greatest (P:=P) hi h)
      rw [lift_kill hk h.le,map_zero]
    exact hj.lower (Nat.le_findGreatest hn' hu)

variable [CompleteSpace H] {L M : Multiset ℂ}

theorem replace_list (h : Quasi T) (hL : (0:ℂ) ∉ L) (hx : realizes (add T φ x) L)
    (hM : (0:ℂ) ∉ M) :
    (∃ v : H, related T φ x v ∧ realizes (add T φ v) M) ↔
      detects (add T φ x) φ (M.card-L.card) := by
  have hf := (finite_list h φ x).mpr ⟨L,hL,hx⟩
  obtain ⟨y,hy⟩ := finite_center h φ x ((finite_spectrum h φ x).mp hf)
  have he := cost h hL ((index_iff h hL).mpr ⟨hy,hx⟩)
  simp_rw [same_family hy]
  rw [visible_list h hy.1 hM,← single_test]
  rcases le_or_gt L.card M.card with hle | hlt
  · rw [he,Nat.sub_add_cancel hle]
  have hc : available (add T φ y) φ L.card := by
    simpa only [zero_add] using (he 0).mp (by intro j hj;omega)
  exact iff_of_true (available_down hc hlt.le) (by intro j hj;omega)

theorem shorter (h : Quasi T) (hL : (0:ℂ) ∉ L) (hx : realizes (add T φ x) L)
    (hM : (0:ℂ) ∉ M) (hle : M.card ≤ L.card) :
    ∃ v : H, related T φ x v ∧ realizes (add T φ v) M :=
  (replace_list h hL hx hM).mpr (Or.inl (Nat.sub_eq_zero_of_le hle))

theorem all_choices (h : Quasi T) (hM : (0:ℂ) ∉ M)
    (hv : related T φ x v) (he : realizes (add T φ v) M) (w : H) :
    (related T φ x w ∧ realizes (add T φ w) M) ↔ w-v ∈ hidden T φ := by
  rw [← same_list h hM he]
  exact and_congr_left' ⟨hv.symm.trans, hv.trans⟩

theorem exact_replacement (h : Quasi T) (hin : Function.Injective T)
    (hL : (0:ℂ) ∉ L) (hx : realizes (add T φ x) L) (hM : (0:ℂ) ∉ M) :
    (∃! v : H, related T φ x v ∧ realizes (add T φ v) M) ↔
      room (add T φ x) (M.card-L.card) := by
  rw [← observed hin, single_test,← replace_list h hL hx hM]
  constructor
  · exact ExistsUnique.exists
  rintro ⟨v,hv,he⟩
  refine ⟨v,⟨hv,he⟩,?_⟩
  intro w hw
  obtain ⟨⟨n,hn⟩,_⟩ := mem_hidden.mp ((all_choices h hM hv he w).mp hw)
  exact sub_eq_zero.mp (power_inj hin _ (hn.trans (map_zero _).symm))

end MathLab.Pole
