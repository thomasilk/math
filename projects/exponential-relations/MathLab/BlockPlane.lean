module

public import MathLab.BlockOverlap

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Outer (still)
namespace Form
variable (p : Form I) (q : Form J)

/-- Push the ith weighted output and compensate by subtracting
the same logarithmic rate on every output. -/
def focus (i k : I) : ℂ := (if i = k then (1:ℂ) else 0) - p.u i

theorem focus_sum (i : I) : ∑ k, p.focus i k * p.u k = 0 := by
  simp [focus,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,p.sum_u]

theorem focus_dot (i : I) (f : I → ℚ) :
    ∑ k, f k • p.focus i k = (f i : ℂ) - (∑ k, f k) • p.u i := by
  simp [focus,smul_sub,Finset.sum_sub_distrib,Finset.sum_smul,Rat.smul_def]

theorem select (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∉ K) (i : I) :
    ∃ d : still K, d.val p.t = 0 ∧ ∀ k, d.val (p.u k) / p.u k = p.focus i k := by
  obtain ⟨d,h0,he⟩ := p.velocities hd r hk ht (fun k => p.focus i k * p.u k) (p.focus_sum i)
  exact ⟨d,h0,fun k => by rw [he,mul_div_cancel_right₀ _ (p.u_ne _)]⟩

def linear (y : ℂ) : Prop := ∃ g : I → ℚ, y = ∑ i, g i • p.u i

/-- The hyperplane equation determines a common denominator for
all the coordinates when viewed from the second representation. -/
theorem common (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (ht : p.t ∉ K) (hq : q.t ∉ K) (h : ∀ j, q.z j ∈ p.enlarge M) :
    ∃ H : ℂ, H ≠ 0 ∧ q.linear H ∧ ∀ i, q.linear (H * p.u i) := by
  obtain ⟨b,⟨j,i,hb⟩,he⟩ := p.rate_matrix q r hq h
  let g (l : J) := ∑ k, b l k
  let H := ∑ l, g l • q.u l
  have eq (k : I) : H * p.u k = ∑ l, b l k • q.u l := by
    obtain ⟨d,hs,hu⟩ := p.select hd r hk ht k
    have hv (l : J) : d.val (q.u l) = b l k • q.u l - (g l • q.u l) * p.u k := by
      have hw := he d hs l
      simp only [hu,p.focus_dot] at hw
      rw [(div_eq_iff (q.u_ne l)).mp hw]
      unfold g
      simp only [Rat.smul_def]
      ring
    have h0 := q.sum_du d.val
    simp only [hv,Finset.sum_sub_distrib,← Finset.sum_mul,sub_eq_zero] at h0
    exact h0.symm
  refine ⟨H,?_,⟨g,rfl⟩,fun k => ⟨fun l => b l k,eq k⟩⟩
  intro hz
  have h0 : ∑ l, b l i • q.u l = 0 := by rw [← eq,hz,zero_mul]
  exact hb (Fintype.linearIndependent_iff.mp (q.u_free hd) (fun l => b l i) h0 j)

end Form
end MathLab.Blocks

