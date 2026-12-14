import MathLab.PoleTailCount

/-! All capacities, list locations and exact common-subspace counts at the threshold. The space in the example is infinite-dimensional. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

theorem dual_infinite : ¬FiniteDimensional ℂ Dual := by
  intro hi
  obtain ⟨n,hn⟩ := killed (M:=⊤) (forward_quasi 0 0) (by infer_instance)
    (fun _ _ => Submodule.mem_top) (Submodule.mem_top : point 0 ∈ (⊤ : Submodule ℂ Dual))
  exact point_ne 0 (power_inj (forward_inj 0 0) _ (hn.trans (map_zero _).symm))

theorem sharp_list (d k : ℕ) {L : Multiset ℂ} (hL : (0:ℂ) ∉ L)
    {x : Dual} (hx : over (forward d k) (gauge d k) x (point k))
    (hl : realizes (add (forward d k) (gauge d k) x) L) :
    L.card ≤ k ∧ x ≠ 0 ∧
    (∀ i < d, diff (forward d k) (gauge d k) x (index L) i = 0) ∧
    diff (forward d k) (gauge d k) x (index L) d = 1 ∧
    (∀ z : ℂ, det (forward d k) (gauge d k) x z =
      (index L).eval z * exp (-1*z^(d+1))) ∧
    Nonempty (Fin (k-L.card) ≃ {M : Submodule ℂ Dual // middle M ∧
      stable (forward d k) M ∧ stable (add (forward d k) (gauge d k) x) M}) := by
  have ht := forward_quasi d k
  have hi := forward_inj d k
  have hp := (index_iff ht hL).mpr ⟨hx,hl⟩
  have hn := (gauge_room d k _).mp ((possible ht hi (gauge_center d k) hL).mp ⟨x,hx,hl⟩)
  refine ⟨hn,related_ne ht hi (point_ne k) hx.rel,?_,?_,?_,tail_count hx hL hl hn⟩
  · intro j hj
    exact (difference ht hp (fun i hi => gauge_early d k i (hi.trans hj))).symm.trans
      (gauge_early d k j hj)
  · exact (difference ht hp (gauge_early d k)).symm.trans (gauge_first d k)
  intro z
  rw [hp.2,det,gauge_response,sub_sub_cancel,mul_comm]

end MathLab.Pole
