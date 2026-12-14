module

public import MathLab.BlockReal

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Row
variable (p : Row I)

theorem equation : ∑ i, p.a i * Real.exp (p.root ^ p.e i) = 1 + p.b * p.root :=
  sub_eq_iff_eq_add.mp p.spec.2

theorem denom : 0 < 1 + p.b * p.root := by
  rw [← p.equation]
  exact Finset.sum_pos (fun i _ => mul_pos (p.ha i) (Real.exp_pos _))
    ⟨p.k,Finset.mem_univ _⟩

theorem denom_ne : 1 + (p.b : ℂ) * p.root ≠ 0 := by
  simpa using Complex.ofReal_ne_zero.mpr p.denom.ne'

theorem coef_alg (i : I) : IsAlgebraic (Algebra.adjoin ℚ ({(p.root : ℂ)} : Set ℂ))
    ((p.a i : ℂ) / (1 + (p.b : ℂ) * p.root)) := by
  let R := Algebra.adjoin ℚ ({(p.root : ℂ)} : Set ℂ)
  have hr : IsAlgebraic R (p.root : ℂ) :=
    isAlgebraic_algebraMap (A := ℂ) (⟨_,Algebra.subset_adjoin (Set.mem_singleton _)⟩ : R)
  rw [div_eq_mul_inv]
  exact (over_singleton (p.alg i)).mul
    (isAlgebraic_one.add ((over_singleton p.hb).mul hr)).inv

/-- Normalize at the solution, so that the affine expression
appears in the denominator of every coefficient. -/
def data : Powers I where
  x := p.root
  hx := Complex.ofReal_ne_zero.mpr p.spec.1.ne'
  k := p.k
  other := p.other
  e := p.e
  one := p.one
  injective := p.inj
  pos := p.pos
  a i := (p.a i : ℂ) / (1 + (p.b : ℂ) * p.root)
  alg := p.coef_alg
  nz i := div_ne_zero (Complex.ofReal_ne_zero.mpr (p.ha i).ne') p.denom_ne
  total := by
    have h := congrArg Complex.ofReal p.equation
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_pow,
      Complex.ofReal_add,Complex.ofReal_one] at h
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← Finset.sum_mul,h,mul_inv_cancel₀ p.denom_ne]

theorem transcendental (hd : Discrepancy) : Transcendental ℚ (p.root : ℂ) :=
  p.data.transcendent hd

/-- An affine relation at the root can only be the zero relation. -/
theorem affine (hd : Discrepancy) {c d : ℂ} (hc : c ∈ Numbers) (hd' : d ∈ Numbers)
    (h : c = d * p.root) : c = 0 ∧ d = 0 := by
  have he : d = 0 := by
    by_contra hn
    have hm := Numbers.div_mem hc hd'
    rw [h,mul_div_cancel_left₀ _ hn] at hm
    exact p.transcendental hd (mem_algebraicClosure_iff.mp hm)
  exact ⟨by rw [h,he,zero_mul],he⟩

end Row

end MathLab.Blocks

