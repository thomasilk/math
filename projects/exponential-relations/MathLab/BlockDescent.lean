module

public import MathLab.BlockVelocities

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Form
variable (p : Form I)

/-- Once the input belongs to a rigid full field, every input lies in
the old rational space, even though we started with a sum of outputs. -/
theorem collapse (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∈ K) :
    ∀ i, p.z i ∈ M := by
  intro i
  by_contra hn
  obtain ⟨f,hf,h⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨d,hk0,he,_⟩ := r.prescribe hd ((Algebra.linearMap ℚ ℂ).comp f) (by
    intro x hx
    rw [LinearMap.comp_apply,LinearMap.mem_ker.mp (h hx),map_zero])
  have h1 (j : I) : f (p.z j) • p.u j = -d (p.u j) := by
    rw [p.du (hk0 _ ht),he _ (p.inside hk ht j),Rat.smul_def]
    change (f (p.z j) : ℂ) * (p.a j * exp (p.z j)) =
      -(p.a j * (-(f (p.z j) : ℂ) * exp (p.z j)))
    ring
  have h2 : (∑ j, f (p.z j) • p.u j) = 0 := by
    simp only [h1,Finset.sum_neg_distrib,p.sum_du,neg_zero]
  exact hf (Fintype.linearIndependent_iff.mp (p.u_free hd) (fun j => f (p.z j)) h2 i)

/-- Independent rational directions cannot move independently along
the algebraic curve. -/
theorem rule_out (hk : Full K) (ht : p.t ∉ K)
    (h : ∀ f : ℂ →ₗ[ℚ] ℂ, (∀ x ∈ K, f x = 0) →
      ∃ d : Delta, ∀ i, d (p.z i) = f (p.z i)) : False := by
  obtain ⟨j,hj⟩ := p.other
  obtain ⟨f,hf,he⟩ := p.assign hk ht (fun i => if i = p.k then 0 else 1)
  obtain ⟨d,hd⟩ := h f hf
  have h0 : d p.t = 0 := by simpa [t] using (hd p.k).trans (he p.k)
  have h1 : d (p.z j) = 1 := by simpa [hj] using (hd j).trans (he j)
  exact zero_ne_one ((p.moves h0 j).symm.trans h1)

theorem descend (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (h : p.t ∈ stage (both K)) : p.t ∈ K := by
  by_contra ht
  apply p.rule_out hk ht
  intro f hf
  obtain ⟨d,he⟩ := Outer.directions hd r f hf
  exact ⟨d,fun i => he _ (p.collapse hd r.expand (fun _ hu => stage_closed hu) h i)⟩

theorem outside_F (hd : Discrepancy) : p.t ∉ Liouvillian := by
  intro h
  obtain ⟨n,hn⟩ := some_round.mp h
  clear h
  induction n with
  | zero => exact p.outside_numbers hn
  | succ n ih =>
    obtain ⟨M,r⟩ := rounds_rigid n
    exact ih (p.descend hd r (rounds_full n) hn)

theorem outside_A (hd : Discrepancy) : p.t ∉ A := by
  intro h
  have hw := p.collapse hd (rigid_A hd) (fun _ hx => algebraic_mem hx) h
  obtain ⟨s,hs,hh⟩ := join_logs p.z hw
  apply p.rule_out Liouvillian_complete.1 (p.outside_F hd)
  intro f hf
  obtain ⟨d,he⟩ := hs.match_values hd f hf
  exact ⟨d,fun i => he _ (hh i)⟩

theorem outside (hd : Discrepancy) : p.t ∉ Outer.L := by
  intro h
  obtain ⟨n,hn⟩ := Outer.in_tower.mp h
  clear h
  induction n with
  | zero => exact p.outside_A hd hn
  | succ n ih =>
    obtain ⟨M,r⟩ := Outer.tower_rigid hd n
    exact ih (p.descend hd r (Outer.tower_closed n) hn)

end Form
end MathLab.Blocks

