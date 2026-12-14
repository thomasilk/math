import MathLab.FrameFill

/-!
The price of losing part of the source.  A is the average clipped operator
after restriction. Y is the average covariance before restriction. Comparing
Y with t A + u P keeps information about trace spent outside the allowed
range. No pair of different draws needs to commute.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

/-- Use a nonnegative test on two directions in the space of operators. -/
theorem two_direction {A Y : Op} {t u : ℝ} (hA : A.IsPositive)
    (hY : Y.IsPositive) (hdom : (Y-A).IsPositive)
    (W : Submodule ℂ E) (hs : proj W * Y = Y)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (2*t-t^2)*tr (A^2) + 2*u*(tr Y - t*tr A) - u^2*finrank ℂ W ≤ tr (Y^2) := by
  have hp : (proj W).IsPositive := by
    have hh : ((proj W).adjoint * proj W).IsPositive := isPositive_adjoint_comp_self _
    rwa [proj_adj,proj_sq] at hh
  have h₁ : tr (A * A) ≤ tr (Y * A) := by
    have h := tr_pair hdom hA
    rwa [sub_mul, tr_sub, sub_nonneg] at h
  have h₂ : tr (proj W * A) ≤ tr A := by
    have h := tr_pair (compl_pos W) hA
    rwa [sub_mul, one_mul, tr_sub, sub_nonneg] at h
  let Z := Y - t • A - u • proj W
  have hz : Z.IsSymmetric :=
    (hY.isSymmetric.sub (real_pos_smul hA ht).isSymmetric).sub
      (real_pos_smul hp hu).isSymmetric
  have h : 0 ≤ tr (Z.adjoint * Z) := tr_nonneg (isPositive_adjoint_comp_self Z)
  rw [hz.adjoint_eq] at h
  dsimp only [Z] at h
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, tr_sub, tr_smul,
    tr_comm A Y, tr_comm A (proj W), tr_comm Y (proj W), hs, proj_sq, proj_trace] at h
  rw [sq A, sq Y]
  linarith only [h, mul_le_mul_of_nonneg_left h₁ ht,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg ht hu)]


/-- Scalar minimization of the preceding quadratic form. The last condition
is the supporting inequality on the parameter r. -/
theorem dual_estimate {s h y v D n r α β c m : ℝ} (hD : 0 < D) (hn : 0 < n)
    (hr : 0 < r) (ha : 0 < α) (hb : 0 ≤ β) (hac : α ≤ c)
    (h0 : 0 ≤ h) (hs : c*n ≤ s) (hv : (α+β)*n ≤ v)
    (hy : D*y ≤ m*n^2) (hm : r*(m - β^2) ≤ α*(2*c-α))
    (htest : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      (2*t-t^2)*h + 2*u*(v - t*s) - u^2*D ≤ y) :
    r*D*h ≤ s^2 := by
  have hs' := (mul_pos (ha.trans_le hac) hn).trans_le hs
  let t := α*n / s
  let u := β*n / D
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hts : t*s = α*n := div_mul_cancel₀ _ hs'.ne'
  have huD : u*D = β*n := div_mul_cancel₀ _ hD.ne'
  have he : α*(2*c-α)*n^2 ≤ (2*t-t^2)*s^2 := by
    calc
      _ ≤ 2*(α*n)*s - (α*n)^2 := by
        linarith only [mul_le_mul_of_nonneg_left hs (mul_pos ha hn).le]
      _ = _ := by rw [← hts]; ring
  have hf : β^2*n^2 ≤ D*(2*u*(v-t*s)-u^2*D) := by
    calc
      _ = 2*(u*D)*((α+β)*n-t*s) - (u*D)^2 := by rw [huD, hts]; ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hu hD.le)]
  have hg : (2*t-t^2)*D*h ≤ (m-β^2)*n^2 := by
    linarith only [hy, hf, mul_le_mul_of_nonneg_left (htest t u ht hu) hD.le]
  have hw : 0 < α*(2*c-α)*n^2 := mul_pos
    (mul_pos ha (by linarith only [ha,hac])) (pow_pos hn _)
  apply le_of_mul_le_mul_right _ hw
  calc
    _ ≤ r*D*h*((2*t-t^2)*s^2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = r*s^2*((2*t-t^2)*D*h) := by ring
    _ ≤ r*s^2*((m-β^2)*n^2) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = s^2*(r*(m-β^2)*n^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
      (sq_nonneg _)

end MathLab.Fill
