module

public import MathLab.BlockTangent

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Outer (still still_apply)

namespace Form
variable (p : Form I) (q : Form J)

theorem vertex_still {d : Delta} (ht : d p.t = 0) {w : ℂ} (h : w ∈ p.vertices) : d w = 0 := by
  rcases h with (rfl | ⟨i,rfl⟩)
  · exact map_zero _
  exact p.moves ht _

theorem vertex_enlarged (M : Submodule ℚ ℂ) {w : ℂ} (h : w ∈ p.vertices) : w ∈ p.enlarge M := by
  rcases h with (rfl | ⟨i,rfl⟩)
  · exact (p.enlarge M).zero_mem
  exact p.new M _

/-- No nonzero rational direction in the newly adjoined inputs can
have an exponential fixed by all motions of the outputs. -/
theorem old_of_fixed (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (ht : p.t ∉ K) {x : ℂ} (hx : x ∈ p.enlarge M)
    (h : ∀ d : still K, d.val p.t = 0 → d.val (exp x) = 0) : x ∈ M := by
  obtain ⟨c,hc,g,he⟩ := hx
  have hg (i : I) : (g i : ℂ) = (∑ j, g j) • p.u i := by
    obtain ⟨d,h0,hu⟩ := p.select hd r hk ht i
    have hr : rate d.val x = 0 := by
      change d.val (exp x) / _ = _
      rw [h d h0,zero_div]
    have hh : rate d.val c = 0 := by
      change d.val (exp c) / _ = _
      rw [still_apply d (r.outputs c hc),zero_div]
    rw [he,map_add,hh,zero_add,map_sum] at hr
    simp only [map_rat_smul,p.output_rate h0,hu,p.focus_dot,sub_eq_zero] at hr
    exact hr
  obtain ⟨i,hi⟩ := p.different p.k
  obtain ⟨d,_,hd1⟩ := p.vary hd r hk ht p.k i
  have hh := congrArg d.val (hg p.k)
  rw [Outer.kill_rat,map_rat_smul,hd1,step,ite_eq_left rfl,ite_eq_right hi.symm,sub_zero,
    Rat.smul_def,mul_one] at hh
  have h0 : ∑ j, g j = 0 := Rat.cast_eq_zero.mp hh.symm
  have h1 : ∀ i, g i = 0 := fun i => Rat.cast_eq_zero.mp (by rw [hg,h0,zero_smul])
  simpa [he,h1] using hc

theorem offset_old (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (hq : q.t ∉ K) (g : ∀ i, p.z i ∈ q.enlarge M)
    {w y : ℂ} (hw : w ∈ q.vertices) (hy : y ∈ q.vertices) (i : I)
    (he : q.fixed (exp (p.z i + w - y) * p.a i)) :
    p.z i + w - y ∈ M := by
  have hm := (q.enlarge M).sub_mem
    ((q.enlarge M).add_mem (g i) (q.vertex_enlarged M hw)) (q.vertex_enlarged M hy)
  apply q.old_of_fixed hd r hk hq hm
  intro d h0
  have hu := he d.val h0
  have ht := q.stationary p r g d h0
  rw [d.val.leibniz,p.fixed_coeff ht,smul_zero,zero_add,smul_eq_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left (p.nz i)

end Form

end MathLab.Blocks

