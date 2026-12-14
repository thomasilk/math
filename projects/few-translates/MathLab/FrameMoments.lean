import MathLab.FrameAverage
import MathLab.FrameJensen

/-!
Sharp bound on expected coverage using the first two traces a and b
of the mean operator. The covered dimension is the codimension of the
intersection of all sampled kernels.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℂ E] in
theorem trace_diag (V : OrthonormalBasis ι ℂ E) {X : Op} {x : ι → ℝ}
    (h : ∀ i, X (V i) = (x i : ℂ) • V i) (t : ℕ) :
    tr (X ^ t) = ∑ i, (x i) ^ t := by
  have he (i) : (X ^ t) (V i) = ((x i : ℂ)^t) • V i := by
    induction t with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  rw [tr, trace_eq_sum_inner _ V, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, V.norm_eq_one, RCLike.ofReal_one,
    one_pow, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem trace_coverage {X : Op} (hX : X.IsPositive) (hY : (1-X).IsPositive)
    (ha : 0 < tr X) (hb : 0 < tr (X^2)) (t : ℕ) :
    tr X ^ 2 / tr (X^2) * (1 - (1 - tr (X^2) / tr X) ^ t) ≤
      (finrank ℂ E : ℝ) - tr ((1-X)^t) := by
  let V := hX.isSymmetric.eigenvectorBasis rfl
  let x := hX.isSymmetric.eigenvalues rfl
  have he (i) : X (V i) = (x i : ℂ) • V i := hX.isSymmetric.apply_eigenvectorBasis _ _
  have hf (i) : (1-X) (V i) = ((1-x i : ℝ) : ℂ) • V i := by
    rw [LinearMap.sub_apply, Module.End.one_apply, he, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul]
  have hl (i) : 0 ≤ x i := hX.nonneg_eigenvalues _ _
  have hu (i) : x i ≤ 1 := by
    have hr := hY.re_inner_nonneg_right (V i)
    rw [hf, inner_smul_right, inner_self_eq_norm_sq_to_K, V.norm_eq_one, RCLike.ofReal_one,
      one_pow, mul_one] at hr
    exact sub_nonneg.mp hr
  have h₁ : ∑ i, x i = tr X := by simpa using (trace_diag V he 1).symm
  have h₂ : ∑ i, x i^2 = tr (X^2) := (trace_diag V he 2).symm
  rw [trace_diag V hf]
  simpa only [Fintype.card_fin] using moment_lower hl hu ha hb h₁ h₂ t

theorem coverage {p : ι → ℝ} {X : ι → Op}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hX : ∀ i, (X i).IsPositive) (hY : ∀ i, (1 - X i).IsPositive)
    (ha : 0 < tr (average p X)) (hb : 0 < tr ((average p X)^2)) (t : ℕ) :
    let a := tr (average p X)
    let b := tr ((average p X)^2)
    a ^ 2 / b * (1 - (1 - b / a) ^ t) ≤ (finrank ℂ E : ℝ) - missed p X ⊤ t := by
  have hr : (1 - average p X).IsPositive := by
    rw [← average_complement _ hn]
    exact average_pos hp hY
  exact le_trans (trace_coverage (average_pos hp hX) hr ha hb t)
    (sub_le_sub_left (spectral_miss hp hn hY t) _)

end MathLab.Fill
