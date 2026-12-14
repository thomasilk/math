module

public import MathLab.CyclePolynomial

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

open Polynomial

variable {x y u v : ℂ} {p q : Polynomial Numbers}

/-- Clear the denominators and separate the two signs of the numerator. -/
theorem clear_relation (h : x ∈ direction y) :
    ∃ (d m n : ℕ), d ≠ 0 ∧ d * x + m * y = n * y := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
  refine ⟨r.den,(-r.num).toNat,r.num.toNat,r.den_nz,?_⟩
  have hd : (r.den : ℂ) * (r : ℂ) = r.num := by exact_mod_cast r.den_mul_eq_num
  have hn : (r.num.toNat : ℂ) - ((-r.num).toNat : ℂ) = (r.num : ℂ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg r.num
  rw [← hr,Rat.smul_def,← mul_assoc,hd,← hn]
  ring

/-- At a transcendental input the degrees of the polynomials recover
the exact rational ratio of the two exponents. -/
theorem recover_degree (hu : Transcendental Numbers u) (hp : exp x = aeval u p)
    (hq : exp y = aeval u q) (h : x ∈ direction y) :
    x * q.natDegree = y * p.natDegree := by
  obtain ⟨d,m,n,hd,he⟩ := clear_relation h
  have hp' : p ≠ 0 := fun h' => exp_ne_zero x (by rw [hp,h',map_zero])
  have hq' : q ≠ 0 := fun h' => exp_ne_zero y (by rw [hq,h',map_zero])
  have hs : p^d * q^m = q^n := by
    apply (transcendental_iff_injective.mp hu)
    rw [map_mul,map_pow,map_pow,map_pow,← hp,← hq,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,
      ← exp_add,he]
  have hc := congrArg natDegree hs
  rw [natDegree_mul (pow_ne_zero _ hp') (pow_ne_zero _ hq'),natDegree_pow,natDegree_pow,
    natDegree_pow] at hc
  have hn : (d : ℂ) * p.natDegree + m * (q.natDegree : ℂ) = n * (q.natDegree : ℂ) := by
    exact_mod_cast hc
  apply mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hd)
  linear_combination (q.natDegree : ℂ) * he - y * hn

/-- Substitution by a nonzero rational multiple preserves polynomial degree. -/
theorem change_scale (hv : v ≠ 0) (h : direction v = direction u)
    (q : Polynomial Numbers) :
    ∃ r : Polynomial Numbers, r.natDegree = q.natDegree ∧ aeval u r = aeval v q := by
  have hm : v ∈ direction u := h ▸ mem_direction v
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  have ha' : a ≠ 0 := fun e => hv (by rw [← ha,e,zero_smul])
  have ht : (a : Numbers) ≠ 0 := by exact_mod_cast ha'
  refine ⟨q.comp (C (a : Numbers) * X),?_,?_⟩
  · rw [natDegree_comp,natDegree_C_mul ht,natDegree_X,mul_one]
  · rw [aeval_comp,map_mul,aeval_C,map_ratCast,aeval_X,← ha,Rat.smul_def]

theorem transcendent_input (hd : Discrepancy) (hu : u ∈ universePoints) :
    Transcendental Numbers u :=
  ((transcendental_on_diagram hd hu).of_tower_top ℚ).extendScalars Numbers

theorem degree_test (hd : Discrepancy) (hu : u ∈ universePoints) (hv : v ∈ universePoints)
    (hp : exp x = aeval u p) (hq : exp y = aeval v q)
    (hx : x ≠ 0) (hy : y ≠ 0) (hp' : p.natDegree ≠ 0) (hq' : q.natDegree ≠ 0)
    (h : x ∈ direction y) :
    x * q.natDegree = y * p.natDegree := by
  have ht := transcendent_input hd hu
  obtain ⟨S,hS,hm⟩ := finite_diagram ((Set.finite_singleton v).insert u)
    (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))
  have hs := hm (Set.mem_insert u {v})
  have hv' := hm (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have e := Edge.of_poly hx (hS.nonzero hs) hp' hp
  have f := Edge.of_poly hy (hS.nonzero hv') hq' hq
  have hdir := hS.next_direction hd hs hv' e f (direction_eq hx h)
  obtain ⟨r,hr,he⟩ := change_scale f.target hdir.symm q
  rw [← hr]
  exact recover_degree ht hp (hq.trans he.symm) h

end MathLab.ExpCycle

