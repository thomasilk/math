module

public import MathLab.FieldDuality

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι : Type} {T : Finset ι} {m : ι → ℤ} {y : ι → ℂ}

/-- Integer combinations that vanish on the indicated vector. -/
def test (T : Finset ι) (m : ι → ℤ) : Submodule ℂ (ι → ℂ) where
  carrier := {u | ∑ i ∈ T, m i • u i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred, Pi.add_apply, smul_add, Finset.sum_add_distrib] at *
    rw [hu,hv,add_zero]
  smul_mem' := by
    intro c u hu
    change ∑ i ∈ T, m i • (c • u i) = 0
    simp_rw [smul_comm (m _) c]
    rw [← Finset.smul_sum, show ∑ i ∈ T, m i • u i = 0 from hu, smul_zero]

theorem test_derivative (d : Delta) (hy : y ∈ test T m) : (d ∘ y) ∈ test T m := by
  change ∑ i ∈ T, m i • y i = 0 at hy
  have hh := congrArg d hy
  rw [map_sum,map_zero] at hh
  simp only [map_zsmul] at hh
  exact hh

/-- If the derivative of each coordinate is minus its square, every positive
moment of the coordinates satisfies the same integer relation. -/
theorem test_power (d : Delta) (h : ∀ i, d (y i) = -(y i)^2) (hy : y ∈ test T m)
    (k : ℕ) : (fun i => (y i)^k.succ) ∈ test T m := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have hn : -((k.succ : ℕ) : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr k.succ_ne_zero)
    apply ((test T m).smul_mem_iff hn).mp
    have hu := test_derivative d ih
    refine Eq.mp (congrArg (fun w => w ∈ test T m) ?_) hu
    funext i
    change d ((y i)^k.succ) = -((k.succ : ℕ) : ℂ) * (y i)^k.succ.succ
    rw [d.leibniz_pow,h,Nat.succ_sub_one,nsmul_eq_mul,smul_eq_mul,pow_succ _ k.succ,pow_succ _ k]
    ring

theorem test_polynomial (d : Delta) (h : ∀ i, d (y i) = -(y i)^2) (hy : y ∈ test T m)
    (p : Polynomial ℂ) : (fun i => p.eval (y i) * y i) ∈ test T m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    exact (test T m).add_mem hp hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial,mul_assoc,← pow_succ]
    exact (test T m).smul_mem a (test_power d h hy k)

/-- A polynomial killing every other value isolates the given coefficient. -/
theorem test_isolate (d : Delta) (h : ∀ i, d (y i) = -(y i)^2) (hy : y ∈ test T m)
    {j : ι} (hj : j ∈ T) (hn : y j ≠ 0) (hs : ∀ i, i ≠ j → y i ≠ y j) :
    m j = 0 := by
  classical
  open Polynomial in
    let p : Polynomial ℂ := ∏ i ∈ T.erase j, (X - C (y i))
    have eval (a : ℂ) : p.eval a = ∏ i ∈ T.erase j, (a - y i) := by
      simp only [p, Polynomial.eval_prod, eval_sub, eval_X,eval_C]
    have hn' : p.eval (y j) ≠ 0 := by
      rw [eval]
      exact Finset.prod_ne_zero_iff.mpr (fun i hi =>
        sub_ne_zero.mpr (Ne.symm (hs i (Finset.mem_erase.mp hi).1)))
    have eq : ∑ i ∈ T, m i • (p.eval (y i) * y i) = 0 := test_polynomial d h hy p
    rw [Finset.sum_eq_single_of_mem j hj] at eq
    · rw [zsmul_eq_mul] at eq
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (mul_ne_zero hn' hn))
    · intro i hi hne
      rw [eval,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,hi⟩) (sub_self (y i)),
        zero_mul,smul_zero]

end MathLab.ClosedTuples

