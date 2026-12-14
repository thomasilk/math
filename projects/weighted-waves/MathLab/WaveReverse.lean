module

public import MathLab.WavePade
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Reverse the Padé polynomials to turn the reciprocal logarithmic slope
into an ordinary polynomial in 1/x. Its degree records the order. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Polynomial

def Q : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => 1+C 2*X
  | n+2 => C (4*(n:ℚ)+6)*X*Q (n+1) + Q n

theorem q_step (n : ℕ) :
    Q (n+2) = C (4*(n:ℚ)+6)*X*Q (n+1) + Q n := by rw [Q]

theorem q_degree (n : ℕ) : (Q n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Q]
  | one =>
    rw [Q,add_comm,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (by norm_num : (2:ℚ) ≠ 0),natDegree_X]
    · rw [natDegree_C_mul (by norm_num : (2:ℚ) ≠ 0),natDegree_X,natDegree_one]
      decide
  | more n h₁ h₂ =>
    have hn : Q (n+1) ≠ 0 := by
      intro he
      simp [he] at h₂
    have hc : 4*(n:ℚ)+6 ≠ 0 := by positivity
    have hv : (C (4*(n:ℚ)+6)*X*Q (n+1)).natDegree = n+2 := by
      rw [mul_assoc,natDegree_C_mul hc,natDegree_mul X_ne_zero hn,natDegree_X,h₂]
      omega
    rw [q_step,natDegree_add_eq_left_of_natDegree_lt (by rw [h₁,hv];omega),hv]

theorem q_eval (n : ℕ) {x : ℂ} (hx : x ≠ 0) : aeval x⁻¹ (Q n)*x^n = P n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P,Q]
  | one =>
    rw [Q, map_add,map_mul,map_one,aeval_C,aeval_X,P]
    norm_num
    field_simp
    ring
  | more n h₁ h₂ =>
    rw [q_step,P_step,map_add,map_mul,map_mul,aeval_C,aeval_X,← h₁,← h₂]
    norm_num
    rw [pow_succ x (n+1),pow_succ]
    field_simp

def M (n : ℕ) := Q n * (Q n).comp (-X)

theorem m_degree (n : ℕ) : (M n).natDegree = n+n := by
  by_cases hn : n = 0
  · simp [hn,M,Q]
  have hq : Q n ≠ 0 := fun h => hn (by rw [← q_degree n,h,natDegree_zero])
  have hd : ((Q n).comp (-X)).natDegree = n := by
    rw [natDegree_comp,natDegree_neg,natDegree_X,mul_one,q_degree]
  have hu : (Q n).comp (-X) ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hd
    exact hn hd.symm
  rw [M,natDegree_mul hq hu,q_degree,hd]

theorem m_eval (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    aeval x⁻¹ (M n)*(-x^2)^n = P n x * P n (-x) := by
  rw [M,map_mul,aeval_comp,map_neg,aeval_X,← q_eval n hx,← q_eval n (neg_ne_zero.mpr hx),
    inv_neg,show -x^2=x*(-x) by ring,mul_pow]
  ring

end MathLab.Waves

