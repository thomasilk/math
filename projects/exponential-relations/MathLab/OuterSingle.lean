module

public import MathLab.OuterAffine
public import MathLab.OuterCompare
public import MathLab.OuterCollapse

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {t x : ℂ} {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}

namespace Point
variable (p : Point t) (w : Point x)
include p w

/-- The extension by a solution introduces no other solution. -/
theorem unique_new (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : t ∉ K)
    (hx : x ∉ K) (inK : x ∈ extend K t) : x = t := by
  obtain ⟨⟨c,hc,q,z,h⟩,⟨e,he,a,b,g⟩⟩ :=
    w.collapse hd (p.rigid_extend hd r hk ht) (extend_full K t) inK
  obtain ⟨hz,hq,hpoly⟩ := p.linearize w r hk ht hx hc he h g
  rw [hz,zero_smul,add_zero] at h
  obtain ⟨hr,hs⟩ := p.compare w hd r hk ht hc he hq h g
  obtain ⟨hc',ha⟩ := p.offset w hq hpoly
  have hu := p.offset_exp w h hr
  have hz' : c = 0 := (numbers_rigid.domain hd c).mpr ⟨hc',hu⟩
  rw [hz',eval_deriv,w.flat,mul_zero] at ha
  rw [← ha,add_zero,add_zero] at hs
  rw [hz',zero_add,Rat.smul_def,hs,one_mul] at h
  exact h

end Point

/-- At each step retain rigidity and full algebraic closure, while
ensuring that every unselected solution is still outside. -/
theorem separate (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (outside : ∀ x ∈ roots, x ∉ K)
    (S : Finset ℂ) (hs : ∀ y ∈ S, y ∈ roots) :
    ∃ (J : IntermediateField ℚ ℂ) (N : Submodule ℚ ℂ), K ≤ J ∧ Rigid N J ∧
      Full J ∧ (∀ y ∈ S, y ∈ J ∧ exp y ∈ J) ∧ (∀ y ∈ roots, y ∉ S → y ∉ J) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨K,M,le_rfl,r,hk,by simp,fun y hy _ => outside y hy⟩
  | @insert u S hu ih =>
    obtain ⟨J,N,hk',r',hj,old,away⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    have hm := hs u (Finset.mem_insert_self u S)
    have hf := away u hm hu
    obtain ⟨p⟩ := hm
    refine ⟨extend J u,enlarge N u p.y,hk'.trans le_extend,p.rigid_extend hd r' hj hf,
      extend_full J u,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with h|h
      · subst y
        exact ⟨mem_extend _ _,out_extend _ _⟩
      exact ⟨le_extend (old y h).1,le_extend (old y h).2⟩
    · intro y hy hny h0
      obtain ⟨w⟩ := hy
      have hn := away y ⟨w⟩ (fun h => hny (Finset.mem_insert_of_mem h))
      exact hny (Finset.mem_insert.mpr (Or.inl (p.unique_new w hd r' hj hf hn h0)))

end MathLab.Outer

