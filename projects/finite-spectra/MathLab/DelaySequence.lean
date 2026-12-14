import MathLab.DelayJet

/-! Factorial moments uniquely determine the zero-free response via the entire Taylor series. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem sequence (h : Quasi T)
    (hz : ∀ n : ℕ, φ ((T^n) x) = (-1:ℂ)^n / (n+1).factorial) :
    ∀ z, response T φ x z = 1 - exp (-z) := by
  let g : ℂ → ℂ := fun z => exp (-1*z)
  have he (n : ℕ) : iteratedDeriv n (test T φ x) 0 = iteratedDeriv n g 0 := by
    unfold g
    simp only [iteratedDeriv_cexp_const_mul, mul_zero, exp_zero, mul_one]
    cases n with
    | zero => simp [test, response]
    | succ k =>
      rw [signal_jet h, hz k, pow_succ]
      have hp : ((k+1).factorial:ℂ) ≠ 0 := by exact_mod_cast (k+1).factorial_ne_zero
      field_simp
  have hd : Differentiable ℂ (test T φ x) :=
    (differentiable_const _).sub (h.response_diff φ x)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  intro z
  have hu : test T φ x z = g z := by
    rw [← Complex.taylorSeries_eq_of_entire hd 0 z, ← Complex.taylorSeries_eq_of_entire hg 0 z]
    simp only [he]
  change 1 - response T φ x z = exp (-1*z) at hu
  rw [neg_one_mul] at hu
  rw [← hu, sub_sub_cancel]

end MathLab.Delay
