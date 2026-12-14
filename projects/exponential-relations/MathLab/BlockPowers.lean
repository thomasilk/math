module

public import MathLab.BlockCurve

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


omit [Fintype I] in
/-- A nonzero evaluation at x cannot be a linear combination of
evaluations at different points, even testing only positive powers. -/
theorem equal_of_powers {x : ℂ} (hx : x ≠ 0) (v : I → ℂ) (T : Finset I) (a : I → ℂ)
    (h : ∀ n : ℕ, x^(n+1) = ∑ i ∈ T, a i * v i ^ (n+1)) : ∃ i, x = v i := by
  induction T using Finset.induction_on generalizing a with
  | empty =>
    have h0 := h 0
    simp only [zero_add,pow_one,Finset.sum_empty] at h0
    exact (hx h0).elim
  | @insert j T hj ih =>
    by_cases he : x = v j
    · exact ⟨j,he⟩
    let b (i : I) := a i * (v i - v j) / (x - v j)
    apply ih b
    intro n
    have hn := sub_ne_zero.mpr he
    apply mul_right_cancel₀ hn
    have h0 := h n
    have h1 := h (n+1)
    rw [Finset.sum_insert hj] at h0 h1
    calc
      _ = x^(n+1+1) - x^(n+1) * v j := by ring
      _ = (∑ i ∈ T, a i * v i^(n+1+1)) - (∑ i ∈ T, a i * v i^(n+1)) * v j := by
        rw [h1,h0]
        ring
      _ = _ := by
        rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        unfold b
        field_simp
        ring

theorem rate_law (d : Delta) {y : ℂ} (hy : y ≠ 0) (h : d (d y) = 0) :
    d (d y / y) = -(d y / y)^2 := by
  have he := congrArg d (div_mul_cancel₀ (d y) hy)
  rw [d.leibniz,h,smul_eq_mul,smul_eq_mul] at he
  apply mul_left_cancel₀ hy
  calc
    _ = -(d y / y * d y) := by linear_combination he
    _ = _ := by field_simp

theorem power_law (d : Delta) {x : ℂ} (h : d x = -x^2) (n : ℕ) :
    d (x^(n+1)) = -((n+1:ℕ):ℂ) * x^(n+1+1) := by
  rw [d.leibniz_pow,h,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul]
  ring

/-- A nonzero logarithmic rate of a linear function of time must
coincide with one of the rates from which it is formed. -/
theorem equal_of_rates (d : Delta) {x : ℂ} (hx : x ≠ 0) (h : d x = -x^2)
    (v : I → ℂ) (hv : ∀ i, d (v i) = -(v i)^2) (b : I → ℚ)
    (he : x = ∑ i, b i • v i) : ∃ i, x = v i := by
  refine equal_of_powers hx v Finset.univ (fun i => (b i : ℂ)) ?_
  intro n
  induction n with
  | zero => simpa only [zero_add,pow_one,Rat.smul_def] using he
  | succ n ih =>
    have hh := congrArg d ih
    simp only [map_sum,d.leibniz,Outer.kill_rat,smul_eq_mul,
      power_law d h,power_law d (hv _)] at hh
    have hn : -((n+1 : ℕ) : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr n.succ_ne_zero)
    apply mul_left_cancel₀ hn
    rw [Finset.mul_sum]
    exact hh.trans (Finset.sum_congr rfl fun i _ => by ring)

end MathLab.Blocks

