module

public import MathLab.FieldPowers
public import MathLab.CycleLambert

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


/-- The positive solution of exp(−x)=x exists and is unique. -/
theorem omega_exists : ∃! x : ℝ, Real.exp (-x) = x := by
  let f (x : ℝ) := x - Real.exp (-x)
  have hc : Continuous f := by unfold f; fun_prop
  have ha : f 0 < 0 := by simp [f]
  have hb : 0 < f 1 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos))
  obtain ⟨x, _, he⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 from zero_le_one)
    hc.continuousOn (show 0 ∈ Set.Ioo (f 0) (f 1) from ⟨ha,hb⟩)
  have hx : Real.exp (-x) = x := (sub_eq_zero.mp he).symm
  refine ⟨x,hx,fun y hy => ?_⟩
  rcases lt_trichotomy y x with h|h|h
  · have hh := Real.exp_lt_exp.mpr (neg_lt_neg h)
    rw [hx,hy] at hh
    exact (h.not_ge hh.le).elim
  · exact h
  · have hh := Real.exp_lt_exp.mpr (neg_lt_neg h)
    rw [hx,hy] at hh
    exact (h.not_ge hh.le).elim

/-- All solutions of t exp(t) = a with a nonzero algebraic are parameters in
the large field but not in the elementary field. -/
theorem lambert_parameter (hd : Discrepancy) {t : ℂ} (ht : t ∈ lambert) :
    t ∈ W ∧ t ∉ Liouvillian := by
  have hn := ht.1
  have ha := ht.2
  have hu : t * exp t ∈ Liouvillian :=
    Liouvillian_complete.1 _ (ha.tower_top (L := Liouvillian))
  have hs : Closed ({t} : Set ℂ) := by
    refine ⟨Set.finite_singleton t,?_⟩
    rintro a (rfl : a = t)
    apply member_alg
    have he := (base ({a} : Set ℂ)).div_mem (elementary_le _ hu)
      (mem_base (Set.mem_singleton a))
    rwa [mul_div_cancel_left₀ _ hn] at he
  exact ⟨hs.output_A (Set.mem_singleton _), fun h => lambert_outside hd hn ha (member_alg h)⟩

theorem omega_lambert {x : ℝ} (h : Real.exp (-x) = x) : (x : ℂ) ∈ lambert := by
  have he : x * Real.exp x = 1 := by
    calc
      _ = Real.exp (-x) * Real.exp x := congrArg (· * Real.exp x) h.symm
      _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hc : (x : ℂ) * exp x = 1 := by
    rw [← ofReal_exp, ← ofReal_mul, he,ofReal_one]
  refine ⟨left_ne_zero_of_mul (hc ▸ one_ne_zero), ?_⟩
  rw [hc]
  exact isAlgebraic_one

/-- A concrete pair of infinite families using the same real parameter. -/
theorem omega_families (hd : Discrepancy) {x : ℝ} (h : Real.exp (-x) = x) :
    AlgebraicIndependent Liouvillian (fun a : Liouvillian => log ((x : ℂ) - (a : ℂ))) ∧
    AlgebraicIndependent A (fun n : ℕ => exp ((x : ℂ) ^ (n + 2))) := by
  obtain ⟨hw,ho⟩ := lambert_parameter hd (omega_lambert h)
  exact ⟨all_shifts hd (W_mem_A hw) ho, powers hd hw ho⟩

end MathLab.ClosedTuples

