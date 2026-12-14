module

public import MathLab.BlockMonomials
public import MathLab.BlockScalar

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Polynomial
namespace Powers
variable (p : Powers I) (q : Powers J)

/-- A nonzero translation would force a power of a difference of
two monomials to equal a signed monomial. Evaluate at one. -/
theorem impossible (hd : Discrepancy) {a b c k : ℕ} (hk : k ≠ 0)
    (h : (p.x^a - p.x^b)^k = (-p.x^b)^c) : False := by
  have he : aeval p.x ((X^a-X^b)^k : ℚ[X]) = aeval p.x ((-X^b)^c : ℚ[X]) := by
    simp only [map_pow,map_sub,map_neg,aeval_X,h]
  have hp := transcendental_iff_injective.mp (p.transcendent hd) he
  have hh := congrArg (Polynomial.eval (1 : ℚ)) hp
  simp only [eval_pow,eval_sub,eval_neg,eval_X,one_pow,sub_self,zero_pow hk] at hh
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hh.symm

theorem no_offset (hd : Discrepancy) {w : ℂ}
    (h : (fun x => x+w) '' (p.form hd).vertices = (q.form hd).vertices) : w = 0 := by
  by_contra hn
  have hw : w ∈ (q.form hd).vertices := by
    rw [← h]
    exact ⟨0,(p.form hd).zero_mem,zero_add w⟩
  have hu := (q.form hd).zero_mem
  rw [← h] at hu
  obtain ⟨u,hu,he⟩ := hu
  change u + w = 0 at he
  have he0 : u ≠ 0 := fun h => hn (by rw [h,zero_add] at he;exact he)
  obtain ⟨j,hj⟩ := p.read hd hu he0
  obtain ⟨k,hk⟩ := q.read hd hw hn
  obtain ⟨i,hi⟩ := (p.form hd).different j
  have hw' : w = -p.x^p.e j := by rw [hj];exact eq_neg_of_add_eq_zero_right he
  have hv : p.x^p.e i + w ≠ 0 := by
    rw [hw',← sub_eq_add_neg]
    exact sub_ne_zero.mpr (fun e => hi (p.injective (p.distinct hd e)).symm)
  have hm : p.x^p.e i + w ∈ (q.form hd).vertices := by
    rw [← h]
    exact ⟨_,p.vertex hd i,rfl⟩
  obtain ⟨l,hl⟩ := q.read hd hm hv
  rw [hw',← sub_eq_add_neg] at hl
  rw [hw'] at hk
  apply p.impossible hd (a := p.e i) (b := p.e j) (c := q.e l) (q.pos k).ne'
  rw [← hl,← hk,← pow_mul,← pow_mul,Nat.mul_comm]

theorem vertices_eq (hd : Discrepancy) (h : (p.form hd).equivalent (q.form hd)) :
    (p.form hd).vertices = (q.form hd).vertices := by
  obtain ⟨w,hw⟩ := h
  rw [p.no_offset q hd hw] at hw
  simpa using hw

theorem eq_of_equivalent (hd : Discrepancy) (h : (p.form hd).equivalent (q.form hd)) :
    p.x = q.x := by
  have he := p.vertices_eq q hd h
  obtain ⟨i,hi⟩ := p.read hd (he.symm ▸ q.primary hd) q.hx
  obtain ⟨j,hj⟩ := q.read hd (he ▸ p.primary hd) p.hx
  have h1 : p.e i * q.e j = 1 := p.distinct hd (by rw [pow_mul,hi,hj,pow_one])
  rw [Nat.eq_one_of_mul_eq_one_right h1,pow_one] at hi
  exact hi

theorem equivalent_of_eq (hd : Discrepancy) (h : p.x = q.x) :
    (p.form hd).equivalent (q.form hd) := by
  apply (p.form hd).collision (q.form hd) hd (Outer.L_rigid hd) Outer.tower_full
    ((p.form hd).outside hd) ((q.form hd).outside hd)
  rw [q.main,← h,← p.main hd]
  exact (p.form hd).main_mem _

end Powers
end MathLab.Blocks

