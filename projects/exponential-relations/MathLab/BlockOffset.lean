module

public import MathLab.BlockRemainder

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Form
variable (p : Form I) (q : Form J)

/-- After translation, the residual offsets already lie in M.
An arbitrary rational reading on M would make all the corrected
speeds rational. This forces every offset to vanish. -/
theorem remove_offsets (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (hq : q.t ∉ K) (g : ∀ i, p.z i ∈ q.enlarge M)
    {w : ℂ} (hw : w ∈ q.vertices) (y : I → ℂ)
    (hy : ∀ i, y i ∈ q.vertices) (he : ∀ i, q.fixed (exp (p.z i + w - y i) * p.a i)) :
    ∀ i, p.z i + w = y i := by
  let e (i : I) := p.z i + w - y i
  have he' (i : I) : e i ∈ M := p.offset_old q hd r hk hq g hw (hy i) i (he i)
  intro i
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show e i ∉ (⊥ : Submodule ℚ ℂ) from fun h => hn (show e i = 0 by simpa using h))
  obtain ⟨d,h⟩ := hd ((Algebra.linearMap ℚ ℂ).comp f).toAddMonoidHom
  obtain ⟨u,h0⟩ := q.input_speed hd r hk hq (d q.t)
  let D := d - u.val
  have ht : D q.t = 0 := sub_eq_zero.mpr h0.symm
  have hh (k : I) : p.speed D k = f (e k) := by
    have h1 : D (e k) - D (exp (e k)) / exp (e k) = (f (e k) : ℂ) := by
      change d (e k) - u.val (e k) - (d (exp (e k)) - u.val (exp (e k))) / exp (e k) = _
      rw [Outer.still_apply u (r.inside (he' k)),Outer.still_apply u (r.outputs _ (he' k)),
        sub_zero,sub_zero]
      exact h _
    have h2 : D (e k) = D (p.z k) := by
      simp [e,q.vertex_still ht hw,q.vertex_still ht (hy k)]
    have h3 := product_rate D (exp_ne_zero (e k)) (p.nz k)
    have h4 : D (exp (e k) * p.a k) = 0 := he k D ht
    rw [h4,zero_div,zero_sub] at h3
    rw [h2,sub_eq_add_neg,h3] at h1
    exact h1
  have h1 := p.rational_still D (fun k => ⟨_,hh k⟩) i
  exact hf (Rat.cast_eq_zero.mp ((hh i).symm.trans h1))

end Form

end MathLab.Blocks

