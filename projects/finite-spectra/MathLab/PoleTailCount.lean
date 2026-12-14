import MathLab.PoleTailOrder
import MathLab.PoleTailLevels

/-! For a list of length n the common nontrivial closed invariant subspaces are exactly the first k-n proper tails. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000
variable {d k : ℕ} {x : Dual} {L : Multiset ℂ}

theorem gauge_in {M : Submodule ℂ Dual} (hm : M ≠ ⊥)
    (ht : stable (forward d k) M) (hs : stable (add (forward d k) (gauge d k) x) M) :
    x ∈ M := by
  obtain ⟨v,hv,hn⟩ := M.ne_bot_iff.mp hm
  obtain ⟨n,h⟩ := not_forall.mp (mt (observable d k v) hn)
  have he := steps_in ht hv n
  apply (M.smul_mem_iff h).mp
  have ha := hs _ he
  rw [feedback] at ha
  simpa using M.sub_mem ha (ht _ he)

theorem tail_criterion (hx : over (forward d k) (gauge d k) x (point k))
    (hL : (0:ℂ) ∉ L) (hl : realizes (add (forward d k) (gauge d k) x) L)
    (hn : L.card ≤ k) (M : Submodule ℂ Dual) :
    (middle M ∧ stable (forward d k) M ∧ stable (add (forward d k) (gauge d k) x) M) ↔
      ∃ j : ℕ, 0 < j ∧ j ≤ k-L.card ∧ M = tailSpace j := by
  have he := orbit_test (M:=M) (forward_quasi d k) (forward_inj d k) hx hL hl
  constructor
  · rintro ⟨hm,ht,hs⟩
    obtain ⟨hp,hu⟩ := (he hm.2.2 ht).mp (gauge_in hm.1 ht hs)
    obtain ⟨j,hj,h⟩ := tail_classes ht (contains_tail hm.2.2 ht hp)
    subst M
    exact ⟨j,(tail_proper _).mp hm.2.1,(null_tail d k L.card j hn hj).mp hu,rfl⟩
  rintro ⟨j,hj,hh,rfl⟩
  have hu : j ≤ k := hh.trans (Nat.sub_le _ _)
  have ht := tail_stable d k j
  refine ⟨⟨tail_ne j,(tail_proper _).mpr hj,tail_closed j⟩,ht,feedback_in ht ?_ (gauge d k)⟩
  exact (he (tail_closed j) ht).mpr ⟨(tail_point _ _).mpr hu,(null_tail d k L.card j hn hu).mpr hh⟩

theorem tail_count (hx : over (forward d k) (gauge d k) x (point k))
    (hL : (0:ℂ) ∉ L) (hl : realizes (add (forward d k) (gauge d k) x) L)
    (hn : L.card ≤ k) :
    Nonempty (Fin (k-L.card) ≃ {M : Submodule ℂ Dual // middle M ∧
      stable (forward d k) M ∧ stable (add (forward d k) (gauge d k) x) M}) := by
  let f : Fin (k-L.card) → {M : Submodule ℂ Dual // middle M ∧ stable (forward d k) M ∧
      stable (add (forward d k) (gauge d k) x) M} := fun i =>
    ⟨tailSpace (i.val+1),(tail_criterion hx hL hl hn _).mpr ⟨_,Nat.succ_pos _,i.isLt,rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro i j he
    exact Fin.ext (Nat.succ.inj (tail_unique (congrArg Subtype.val he)))
  intro M
  obtain ⟨j,hj,hk,hm⟩ := (tail_criterion hx hL hl hn _).mp M.property
  obtain _|j := j
  · omega
  exact ⟨⟨j,hk⟩,Subtype.ext hm.symm⟩

end MathLab.Pole
