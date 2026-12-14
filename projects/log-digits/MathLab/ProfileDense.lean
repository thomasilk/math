module

public import MathLab.ProfileCell

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

/-- Every interval on the right of a readable number contains an initial
value whose greedy orbit has the desired exact sequence of levels. -/
def Frequent (a : ℕ → ℕ) : Prop :=
  ∀ t u : ℝ, seed ≤ t → t < u →
    ∃ v : ℝ, t < v ∧ v < u ∧ ∀ k, At (orbit v k:ℂ) (a k)

theorem frequent_odd (hd : Discrepancy) (h : ∀ k, a k = 2*(j+k)+1) :
    Frequent a := by
  intro t u ht hu
  obtain ⟨s,hs,_,he⟩ := odd_start hd j
  obtain ⟨q,hq,hl,hh⟩ := hit hs ht hu
  refine ⟨q*s,hl,hh,fun k => ?_⟩
  rw [h]
  apply odd_orbit hd (ht.trans hl.le)
  rw [ofReal_mul,ofReal_ratCast]
  exact he.rat_scale hq

theorem frequent_single (hd : Discrepancy) (hj : j ≤ i) (hi : i ≤ j+2)
    (h : a 0 = 2*i) (hh : ∀ k, a (1+k) = 2*(j+k)+1) : Frequent a := by
  intro t u ht hu
  obtain ⟨s,hs⟩ := pivot hd hj hi
  obtain ⟨v,hl,hv,hv0,hv1⟩ := hs.dense ht hu
  refine ⟨v,hl,hv,?_⟩
  rintro (_|n)
  · rw [h]
    exact hv0
  · have hg := ht.trans hl.le
    rw [add_comm n 1,hh,add_comm 1 n,orbit,iterate_succ_apply]
    exact odd_orbit hd (step hg).1 (hv1.follows (greedy_edge hg)) n

theorem frequent_prepend (hd : Discrepancy) (he : a 0 = a 1+2) (h1 : a 1 = 2*j)
    (h : Frequent (fun n => a (n+1))) : Frequent a := by
  intro t u ht hu
  obtain ⟨w,hw,hw'⟩ := lift_branch ht hu
  obtain ⟨v,hv,hv',hp⟩ := h _ _ (step ht).1 hw
  obtain ⟨b,hb,hb',e⟩ := hw' _ hv hv'
  refine ⟨b,hb,hb',?_⟩
  rintro (_|n)
  · have h0 : At (v:ℂ) (a 1) := hp 0
    rw [h1,← e] at h0
    rw [he,h1,show 2*j+2 = 2*(j+1) by omega]
    exact downwards hd (greedy_edge (ht.trans hb.le)) h0
  · rw [orbit,iterate_succ_apply,e]
    exact hp n

theorem frequent_turn (hd : Discrepancy) (hj : j ≤ i) (hi : i ≤ j+2) (p : ℕ)
    (h : ∀ k, k ≤ p → a k = 2*(i+(p-k)))
    (hh : ∀ k, a (p+1+k) = 2*(j+k)+1) : Frequent a := by
  induction p generalizing a with
  | zero => exact frequent_single hd hj hi (h 0 le_rfl) hh
  | succ p ih =>
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    apply frequent_prepend (j := i+p) hd (by omega) (by omega)
    apply ih
    · intro k hk
      have he := h (k+1) (by omega)
      change a (k+1) = _
      omega
    · intro k
      rw [show p+1+k+1 = p.succ+1+k by omega]
      exact hh k

theorem frequent (hd : Discrepancy) (h : Shape a) : Frequent a := by
  rcases h with ⟨j,h⟩|⟨p,i,j,hj,hi,h,hh⟩
  · exact frequent_odd hd h
  · exact frequent_turn hd hj hi p h hh

end MathLab.ElPaths.Levels

