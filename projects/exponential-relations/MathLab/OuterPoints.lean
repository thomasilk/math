module

public import MathLab.OuterScalars

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


/-- The normalized equation a exp(t) + b exp(P(t)) = 1.
There is no linear term in P. The coefficients, including a,b, are algebraic. -/
structure Point (t : ℂ) where
  nz : t ≠ 0
  a : ℂ
  b : ℂ
  a_alg : a ∈ Numbers
  b_alg : b ∈ Numbers
  ha : a ≠ 0
  hb : b ≠ 0
  P : ℂ[X]
  alg : Over Numbers P
  high : 2 ≤ P.natDegree
  flat : P.coeff 1 = 0
  balance : a * exp t + b * exp (P.eval t) = 1

variable {t : ℂ} {K : IntermediateField ℚ ℂ}

/-- A solution is indexed by its coordinate, irrespective of its witnesses. -/
def roots : Set ℂ := {t | Nonempty (Point t)}

theorem rational_in (K : IntermediateField ℚ ℂ) (q : ℚ) : (q : ℂ) ∈ K :=
  K.algebraMap_mem q

theorem kill_rat (d : Delta) (q : ℚ) : d (q : ℂ) = 0 :=
  d.map_algebraMap q

namespace Point

variable (p : Point t)

def y := p.P.eval t
def u := p.a * exp t
def v := p.b * exp p.y
def ratio := p.u / p.v

theorem u_ne : p.u ≠ 0 := mul_ne_zero p.ha (exp_ne_zero _)
theorem v_ne : p.v ≠ 0 := mul_ne_zero p.hb (exp_ne_zero _)

theorem total : p.u + p.v = 1 := p.balance

theorem move {d : Delta} (hx : d t = 0) : d p.y = 0 := p.alg.alg_zero hx

theorem a_zero (d : Delta) : d p.a = 0 :=
  algebraic_zero d (mem_algebraicClosure_iff.mp p.a_alg)

theorem b_zero (d : Delta) : d p.b = 0 :=
  algebraic_zero d (mem_algebraicClosure_iff.mp p.b_alg)

theorem du (d : Delta) : d p.u = p.a * d (exp t) := by
  rw [u,d.leibniz,p.a_zero,smul_zero,add_zero,smul_eq_mul]

theorem dv (d : Delta) : d p.v = p.b * d (exp p.y) := by
  rw [v,d.leibniz,p.b_zero,smul_zero,add_zero,smul_eq_mul]

theorem pair (d : Delta) : d p.u + d p.v = 0 := by
  rw [← map_add,p.total,d.map_one_eq_zero]

theorem paired (d : Delta) : d p.v = - d p.u :=
  eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (p.pair d))

theorem y_over (hk : Full K) (hx : t ∈ K) : p.y ∈ K :=
  (p.alg.mono (numbers_le hk)).eval_mem hx

end Point

end MathLab.Outer

