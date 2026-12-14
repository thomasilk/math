module

public import MathLab.OuterRank
public import MathLab.OuterCollapse

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ} {t : ℂ}

theorem directions (hd : Discrepancy) (r : Rigid M K) (f : ℂ →ₗ[ℚ] ℂ)
    (hf : ∀ x ∈ K, f x = 0) :
    ∃ d : Delta, ∀ x ∈ both K, d x = f x := by
  obtain ⟨d,hk,_,he⟩ := r.prescribe hd f (fun _ hx => hf _ (r.inside hx))
  refine ⟨d,fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ha|ha
    · exact (hk a ha).trans (hf _ ha).symm
    · exact he _ ha
  | zero => rw [map_zero,map_zero]
  | add a b _ _ h g => rw [map_add,map_add,h,g]
  | smul a b _ h => rw [map_rat_smul,map_rat_smul,h]

namespace Point

variable (p : Point t)
include p

theorem descend (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (hx : t ∈ stage (both K)) : t ∈ K := by
  obtain ⟨ht,hy⟩ := p.collapse hd r.expand (fun x h => stage_closed h) hx
  by_contra hn
  obtain ⟨f,hf,h0,h1⟩ := p.assign hk hn 0 1
  obtain ⟨d,h⟩ := directions hd r f hf
  have ha := p.move ((h _ ht).trans h0)
  exact zero_ne_one (ha.symm.trans ((h _ hy).trans h1))

theorem outside_round (hd : Discrepancy) (n : ℕ) : t ∉ rounds n := by
  induction n with
  | zero =>
    intro h
    exact p.nz (p.collapse hd numbers_rigid numbers_full h).1
  | succ n ih =>
    intro h
    obtain ⟨M,hM⟩ := rounds_rigid n
    exact ih (p.descend hd hM (rounds_full n) h)

theorem outside_F (hd : Discrepancy) : t ∉ Liouvillian := by
  intro h
  obtain ⟨n,hn⟩ := some_round.mp h
  exact p.outside_round hd n hn

theorem outside_A (hd : Discrepancy) : t ∉ A := by
  intro h
  obtain ⟨ht,hy⟩ := p.collapse hd (rigid_A hd) (fun x h => algebraic_mem h) h
  have hw (i : Bool) : p.inputs i ∈ W := by cases i; exact hy; exact ht
  obtain ⟨s,hs,hh⟩ := join_logs p.inputs hw
  obtain ⟨f,hf,h0,h1⟩ := p.assign (K := Liouvillian)
    Liouvillian_complete.1 (p.outside_F hd) 0 1
  obtain ⟨d,h⟩ := hs.match_values hd f hf
  have ha := p.move ((h _ (hh true)).trans h0)
  exact zero_ne_one (ha.symm.trans ((h _ (hh false)).trans h1))

end Point

end MathLab.Outer

