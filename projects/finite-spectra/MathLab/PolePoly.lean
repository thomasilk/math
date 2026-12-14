import MathLab.PoleRatio

/-! The coefficients of the polynomial are the readings along a finite chain. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def code (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (v : H) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => 1 + X * (code S φ (S v) n - 1 - C (φ v))

@[simp] theorem code0 (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (v : H) (n : ℕ) :
    (code S φ v n).eval 0 = 1 := by cases n <;> simp [code]

@[simp] theorem coeff_zero (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (v : H) (n : ℕ) :
    (code S φ v n).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,code0]

theorem code_ne (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (v : H) (n : ℕ) :
    code S φ v n ≠ 0 := by
  intro h
  have he := code0 S φ v n
  rw [h, eval_zero] at he
  exact zero_ne_one he

theorem coeff_code (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (v : H) (n j : ℕ) :
    (code S φ v n).coeff (j+1) = if j < n then -φ ((S^j) v) else 0 := by
  induction n generalizing v j with
  | zero => simp [code,coeff_one]
  | succ n ih =>
    rw [code,coeff_add,coeff_X_mul,coeff_sub,coeff_sub]
    cases j with
    | zero => simp [coeff_one]
    | succ j =>
      rw [ih, pow_succ, mul_apply_eq_comp]
      simp [coeff_one]

theorem degree_le (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (v : H) (n : ℕ) :
    (code S φ v n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  rintro (_|j) hj
  · omega
  · rw [coeff_code,ite_eq_right (by omega)]

/-- A nonzero last reading detects the exact degree. -/
theorem degree_eq (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H)
    (hk : ((add T φ y)^(n+1)) v = 0) (hn : ((add T φ y)^n) v ≠ 0) :
    (code (add T φ y) φ v (n+1)).natDegree = n+1 := by
  apply le_antisymm (degree_le _ _ _ _)
  apply le_natDegree_of_ne_zero
  rw [coeff_code, ite_eq_left (Nat.lt_succ_self _)]
  rw [pow_succ',mul_apply_eq_comp] at hk
  exact neg_ne_zero.mpr (seen hin hk hn)

variable [CompleteSpace H]

theorem code_det (h : Quasi S) (φ : H →L[ℂ] ℂ) (hk : (S^n) v = 0) (z : ℂ) :
    det S φ v z = (code S φ v n).eval z := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hk
    simp [hk,code,det,response,entry]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hk
    rw [code,eval_add,eval_one,eval_mul,eval_X,eval_sub,eval_sub,eval_one,eval_C,← ih hk]
    unfold det response
    linear_combination -z*h.step φ v z

end MathLab.Pole
