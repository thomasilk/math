module

public import MathLab.OuterExample
public import MathLab.OuterWitness

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


abbrev Levels := {c : ℝ // 2 < c ∧ (c : ℂ) ∈ Numbers}
abbrev Address := ℕ × Levels

/-- The first index n refers to the power n+2. -/
def entry (i : Address) : ℝ :=
  (positive_power (Nat.le_add_left 2 i.1) i.2.property.1).exists.choose

theorem entry_spec (i : Address) :
    0 < entry i ∧ level (i.1+2) (entry i) = i.2.val :=
  (positive_power (Nat.le_add_left 2 i.1) i.2.property.1).exists.choose_spec

theorem lift_level {x c : ℝ} {n : ℕ} (he : level n x = c) :
    exp (x : ℂ) + exp ((x : ℂ)^n) = (c : ℂ) := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_exp,← Complex.ofReal_exp,← Complex.ofReal_add]
  exact congrArg Complex.ofReal he

theorem level_ne (c : Levels) : (c.val : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have := c.property.1
  linarith

def rootAt (i : Address) : roots :=
  ⟨entry i,sum_root (Nat.le_add_left 2 i.1) (Complex.ofReal_ne_zero.mpr (entry_spec i).1.ne')
    i.2.property.2 (level_ne _) (lift_level (entry_spec i).2)⟩

theorem distinguish_levels (hd : Discrepancy) {m n : ℕ} {x : ℂ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {c d : Levels} (hx : x ≠ 0)
    (e : exp x + exp (x^m) = (c.val : ℂ)) (f : exp x + exp (x^n) = (d.val : ℂ)) :
    m = n ∧ c = d := by
  let p := power_point hm hx c.property.2 (level_ne c) e
  let w := power_point hn hx d.property.2 (level_ne d) f
  obtain ⟨ha,_,h⟩ := p.unique_equation w hd
  have he := congrArg Polynomial.natDegree h
  change (X^m : ℂ[X]).natDegree = (X^n : ℂ[X]).natDegree at he
  rw [natDegree_X_pow,natDegree_X_pow] at he
  change (c.val : ℂ)⁻¹ = (d.val : ℂ)⁻¹ at ha
  exact ⟨he,Subtype.ext (Complex.ofReal_injective (inv_injective ha))⟩

theorem rootAt_inj (hd : Discrepancy) : Function.Injective rootAt := by
  intro i j hij
  have h : (entry i : ℂ) = (entry j : ℂ) := congrArg Subtype.val hij
  have g := lift_level (entry_spec j).2
  rw [← h] at g
  obtain ⟨hn,hc⟩ := distinguish_levels hd (Nat.le_add_left 2 i.1) (Nat.le_add_left 2 j.1)
    (c := i.2) (d := j.2) (Complex.ofReal_ne_zero.mpr (entry_spec i).1.ne')
    (lift_level (entry_spec i).2) g
  exact Prod.ext (Nat.add_right_cancel hn) hc

def table (i : Address × Bool) : ℂ :=
  if i.2 then entry i.1 else exp (entry i.1 : ℂ)

theorem array (hd : Discrepancy) : AlgebraicIndependent L table :=
  (all hd).comp (fun i : Address × Bool => (rootAt i.1,i.2))
    (fun _ _ h => Prod.ext (rootAt_inj hd (congrArg Prod.fst h))
      (congrArg (fun i : roots × Bool => i.2) h))

end MathLab.Outer

