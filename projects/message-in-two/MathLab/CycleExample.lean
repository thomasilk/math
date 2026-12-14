module

public import MathLab.CycleApplications
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- A concrete pair of real numbers, specified without any choices of
branches or approximate data. -/
def system (z : ℝ × ℝ) : Prop :=
  Real.exp z.1 = z.2 ^ 2 + 2 ∧ Real.exp z.2 = z.1 ^ 2 + 3

theorem seven_lt_exp : 7 < Real.exp 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

theorem system_exists : ∃ z, system z ∧ 1 < z.1 ∧ z.1 < z.2 ∧ z.2 < 2 := by
  let f := fun t : ℝ => Real.log (t^2 + 3)
  let g := fun t : ℝ => Real.exp t - ((f t)^2 + 2)
  have hc : Continuous f := Continuous.log (by fun_prop) (fun t => ne_of_gt (by positivity))
  have hg : Continuous g := by unfold g; fun_prop
  have ha : g 1 < 0 := by
    have hu : 1 < f 1 := (Real.lt_log_iff_exp_lt (by positivity)).mpr (by
      nlinarith [Real.exp_one_lt_d9])
    unfold g
    nlinarith [Real.exp_one_lt_d9]
  have hb : 0 < g 2 := by
    have hu : f 2 < 2 := (Real.log_lt_iff_lt_exp (by positivity)).mpr (by
      nlinarith [seven_lt_exp])
    have hv : 0 < f 2 := Real.log_pos (by norm_num)
    unfold g
    nlinarith [seven_lt_exp]
  obtain ⟨x, ⟨hx,hx'⟩, h⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 2 by norm_num)
    hg.continuousOn (show 0 ∈ Set.Ioo (g 1) (g 2) from ⟨ha,hb⟩)
  have he : Real.exp x = (f x)^2 + 2 := sub_eq_zero.mp h
  have hk : Real.exp (f x) = x^2 + 3 := Real.exp_log (by positivity)
  have hu : 0 < f x := Real.log_pos (by nlinarith [sq_nonneg x])
  refine ⟨(x, f x), ⟨he,hk⟩, hx, ?_, ?_⟩
  · change x < f x
    by_contra! h'
    have hh := Real.exp_le_exp.mpr h'
    nlinarith
  · change f x < 2
    rw [← Real.exp_lt_exp,hk]
    nlinarith [seven_lt_exp]

/-- exp t - t² is strictly increasing on the real line. -/
theorem exp_square_mono : StrictMono (fun t : ℝ => Real.exp t - t^2) := by
  apply strictMono_of_deriv_pos
  intro t
  have h : HasDerivAt (fun t : ℝ => Real.exp t - t^2) (Real.exp t - 2*t) t := by
    simpa [Pi.sub_def,Pi.pow_def] using (Real.hasDerivAt_exp t).sub ((hasDerivAt_id' t).pow 2)
  rw [h.deriv]
  by_cases ht : 0 < t
  · have hu : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hv : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    have hk : Real.exp (t - 1) * Real.exp 1 = Real.exp t := by
      rw [← Real.exp_add,sub_add_cancel]
    nlinarith [mul_le_mul_of_nonneg_right hv (Real.exp_pos 1).le,mul_lt_mul_of_pos_left hu ht]
  · linarith [Real.exp_pos t]

variable {z w : ℝ × ℝ}

theorem system.positive (h : system z) : 0 < z.1 ∧ 0 < z.2 := by
  constructor
  · rw [← Real.exp_lt_exp,Real.exp_zero,h.1]
    nlinarith [sq_nonneg z.2]
  · rw [← Real.exp_lt_exp,Real.exp_zero,h.2]
    nlinarith [sq_nonneg z.1]

theorem system.le (h : system z) (k : system w) : z.1 ≤ w.1 := by
  by_contra! ht
  have hv : w.2 < z.2 := by
    rw [← Real.exp_lt_exp,k.2,h.2]
    nlinarith [k.positive.1]
  have ha := exp_square_mono ht
  have hb := exp_square_mono hv
  dsimp only at ha hb
  linarith [h.1,h.2,k.1,k.2]

theorem system.unique (h : system z) (k : system w) : z = w := by
  have he := le_antisymm (h.le k) (k.le h)
  exact Prod.ext he (Real.exp_injective (by rw [h.2,k.2,he]))

theorem system_unique : ∃! z, system z := by
  obtain ⟨z,h,_⟩ := system_exists
  exact ⟨z,h,fun _ k => k.unique h⟩

theorem system.bounds (h : system z) : 1 < z.1 ∧ z.1 < z.2 ∧ z.2 < 2 := by
  obtain ⟨u,k,hk⟩ := system_exists
  rwa [h.unique k]

open Polynomial

theorem system.independent (h : system z) (hd : Discrepancy) :
    AlgebraicIndependent Liouvillian (fun i : ({(z.1 : ℂ),(z.2 : ℂ)} : Set ℂ) => (i : ℂ)) := by
  apply two_independent (p := X^2 + C 2) (q := X^2 + C 3) hd
    (ofReal_ne_zero.mpr h.positive.1.ne') (ofReal_ne_zero.mpr h.positive.2.ne')
    (ofReal_injective.ne h.bounds.2.1.ne) (by simp) (by simp)
  · rw [← ofReal_exp,h.1]
    norm_num [map_ofNat]
  · rw [← ofReal_exp,h.2]
    norm_num [map_ofNat]

end MathLab.ExpCycle

