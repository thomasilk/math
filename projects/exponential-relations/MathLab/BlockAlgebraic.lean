module

public import MathLab.BlockCurve

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


omit [Fintype I] in
/-- An algebraic linear combination of exponentials of nonzero
algebraic arguments cannot be 1. The arguments may repeat. -/
theorem algebraic_sum (hd : Discrepancy) (z : I → ℂ) (hz : ∀ i, z i ∈ Numbers)
    (hn : ∀ i, z i ≠ 0) (T : Finset I) (a : I → ℂ) (ha : ∀ i, a i ∈ Numbers) :
    ∑ i ∈ T, a i * exp (z i) ≠ 1 := by
  induction T using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i T hi ih =>
    intro h
    obtain ⟨d,he⟩ := hd (AddMonoidHom.id ℂ)
    have h0 (x : ℂ) (hx : x ∈ Numbers) : d x = 0 :=
      Outer.numbers_le (full_constants d) hx
    have h1 (j : I) : d (exp (z j)) = -z j * exp (z j) := by
      have hh : d (z j) - d (exp (z j)) / exp (z j) = z j := he _
      rw [h0 _ (hz j),zero_sub,neg_eq_iff_eq_neg] at hh
      exact (div_eq_iff (exp_ne_zero _)).mp hh
    have h2 (j : I) : d (a j * exp (z j)) = -(z j * (a j * exp (z j))) := by
      rw [d.leibniz,h0 _ (ha j),smul_zero,add_zero,smul_eq_mul,h1]
      ring
    have h3 := congrArg d h
    rw [map_sum,d.map_one_eq_zero] at h3
    simp only [h2,Finset.sum_neg_distrib,neg_eq_zero] at h3
    let b (j : I) := (1 - z j / z i) * a j
    have hb (j : I) : b j ∈ Numbers :=
      Numbers.mul_mem (Numbers.sub_mem Numbers.one_mem (Numbers.div_mem (hz j) (hz i))) (ha j)
    apply ih b hb
    have h4 : ∑ j ∈ insert i T, b j * exp (z j) = 1 := by
      calc
        _ = ∑ j ∈ insert i T, (a j * exp (z j) - z j * (a j * exp (z j)) / z i) := by
          apply Finset.sum_congr rfl
          intro j _
          unfold b
          ring
        _ = 1 := by
          rw [Finset.sum_sub_distrib,h]
          simp only [div_eq_mul_inv,← Finset.sum_mul,h3,zero_mul,sub_zero]
    have hh : b i = 0 := by simp [b,hn i]
    rw [Finset.sum_insert hi,hh,zero_mul,zero_add] at h4
    exact h4

/-- The data for a sum with distinct positive powers, one of them
equal to one. No ordering of the terms is assumed. -/
structure Powers (I : Type) [Fintype I] where
  x : ℂ
  hx : x ≠ 0
  k : I
  other : ∃ i, i ≠ k
  e : I → ℕ
  pos : ∀ i, 0 < e i
  one : e k = 1
  injective : Function.Injective e
  a : I → ℂ
  alg : ∀ i, IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) (a i)
  nz : ∀ i, a i ≠ 0
  total : ∑ i, a i * exp (x ^ e i) = 1

namespace Powers
variable (p : Powers I)

theorem transcendent (hd : Discrepancy) : Transcendental ℚ p.x := by
  intro h
  have hx : p.x ∈ Numbers := mem_algebraicClosure_iff.mpr h
  exact algebraic_sum hd (fun i => p.x ^ p.e i) (fun i => Numbers.pow_mem hx (p.e i))
    (fun i => pow_ne_zero _ p.hx) Finset.univ p.a (fun i => transfer numbers_full hx (p.alg i)) p.total

end Powers
end MathLab.Blocks

