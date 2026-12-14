module

public import MathLab.TwinTogether
public import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- Extend a linear map on M by zero on N when both prescriptions
agree on the intersection. -/
theorem separate (f : ℂ →ₗ[ℚ] ℂ) (hf : ∀ a ∈ M, a ∈ N → f a = 0) :
    ∃ g : ℂ →ₗ[ℚ] ℂ, (∀ a ∈ M, g a = f a) ∧ ∀ a ∈ N, g a = 0 := by
  let p := N.mkQ.comp M.subtype
  obtain ⟨j,hj⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    p.range_rangeRestrict
  obtain ⟨u,hu⟩ := ((f.comp M.subtype).comp j).exists_extend
  refine ⟨u.comp N.mkQ,?_,?_⟩
  · intro a ha
    let b : M := ⟨a,ha⟩
    let c := j (p.rangeRestrict b)
    have hc : p c = p b := congrArg Subtype.val
      (LinearMap.congr_fun hj (p.rangeRestrict b))
    have h : (c : ℂ) - a ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub]
      exact sub_eq_zero.mpr hc
    have hh := hf _ (M.sub_mem c.property ha) h
    rw [map_sub,sub_eq_zero] at hh
    exact (LinearMap.congr_fun hu (p.rangeRestrict b)).trans hh
  · intro a ha
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero N).mpr ha,
      map_zero]

/-- Replace a derivation fixing K by another that agrees with it on the
entire upward tower, and simultaneously kills the entire downward one. -/
theorem split_derivation (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (d : Delta) (h0 : ∀ a ∈ K, d a = 0) :
    ∃ e : Delta, (∀ a ∈ up K, e a = d a) ∧ ∀ a ∈ down K, e a = 0 := by
  have rd := down_rigid r hk
  let f := d.toLinearMap - (rate d).toRatLinearMap
  obtain ⟨g,hg,hh⟩ := separate (M := (up K).toSubmodule) (N := inputs (down K)) f (by
    intro a ha hb
    have hm := (crossing r hd hk a).mp ⟨ha,rd.outputs a hb⟩
    change d a - d (exp a) / exp a = 0
    rw [h0 _ (r.inside hm),h0 _ (r.outputs _ hm),zero_div,sub_zero])
  obtain ⟨e,he⟩ := hd g.toAddMonoidHom
  refine ⟨e,?_,rd.kill e (fun a ha => (he a).trans (hh a ha))⟩
  intro a ha
  obtain ⟨n,hn⟩ := mem_up.mp ha
  exact agree (r.next n) e d (fun z hz =>
    (he z).trans (hg z (mem_up.mpr ⟨n,hz⟩))) _ (height_mono K (Nat.le_succ n) hn)

end MathLab.Towers

