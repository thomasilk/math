module

public import MathLab.BlockScalar

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Outer (still)
theorem product_rate (d : Delta) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    d (x*y) / (x*y) - d x / x = d y / y := by
  rw [d.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

namespace Form
variable (p : Form I) (q : Form J)

/-- The common denominator and each numerator are individually
multiples of vertex exponentials by factors fixed along output motions. -/
theorem coordinates (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (ht : p.t ∉ K) (hq : q.t ∉ K)
    (h : ∀ j, q.z j ∈ p.enlarge M) (g : ∀ i, p.z i ∈ q.enlarge M) :
    ∃ H : ℂ, H ≠ 0 ∧ q.scaled H ∧ ∀ i, q.scaled (H * p.u i) := by
  obtain ⟨H,hH,first,rest⟩ := p.common q hd r hk ht hq h
  obtain ⟨b,_,he⟩ := q.rate_matrix p r ht g
  have hf (i : I) (d : still K) (h0 : d.val q.t = 0) :
      d.val (H * p.u i) / (H * p.u i) - d.val H / H =
        ∑ j, b i j • (d.val (q.u j) / q.u j) :=
    (product_rate d.val hH (p.u_ne i)).trans (he d h0 i)
  refine ⟨H,hH,?_,fun i => q.classify hd r hk hq (mul_ne_zero hH (p.u_ne i)) hH
    (p.numerator hd i hH) (rest i) first (b i) (hf i)⟩
  refine q.classify hd r hk hq hH (mul_ne_zero hH (p.u_ne p.k))
    ((p.numerator hd p.k hH).symm hH) first (rest p.k) (fun j => -b p.k j) ?_
  intro d hd0
  simp only [neg_smul,Finset.sum_neg_distrib,← hf p.k d hd0,neg_sub]

theorem translate_up_to_logs (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (ht : p.t ∉ K) (hq : q.t ∉ K)
    (h : ∀ j, q.z j ∈ p.enlarge M) (g : ∀ i, p.z i ∈ q.enlarge M) :
    ∃ w ∈ q.vertices, ∀ i, ∃ y ∈ q.vertices, q.fixed (exp (p.z i + w - y) * p.a i) := by
  obtain ⟨H,hH,⟨w,hw,c,hc,he⟩,hs⟩ := p.coordinates q hd r hk ht hq h g
  refine ⟨w,hw,fun i => ?_⟩
  obtain ⟨y,hy,a,ha,hy'⟩ := hs i
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (he ▸ hH)
  have h0 : c * p.a i ≠ 0 := mul_ne_zero hc0 (p.nz i)
  have hv : exp (p.z i + w - y) = a / (c * p.a i) := by
    rw [exp_sub,exp_add]
    apply (div_eq_div_iff (exp_ne_zero y) h0).mpr
    rw [he,u] at hy'
    linear_combination hy'
  refine ⟨y,hy,?_⟩
  have heq : exp (p.z i + w - y) * p.a i = a / c := by
    rw [hv]
    field_simp [p.nz i]
  rw [heq]
  intro d hd0
  exact (constants d).div_mem (ha d hd0) (hc d hd0)

end Form
end MathLab.Blocks

