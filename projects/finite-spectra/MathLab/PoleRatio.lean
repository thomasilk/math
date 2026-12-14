import MathLab.PoleBase

/-! Changing the base operator changes the determinant by a scalar factor. No finite-dimensional approximation is required. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable [CompleteSpace H]

theorem ratio (h : Quasi T) (hy : Quasi (add T φ y)) (x : H) (z : ℂ) :
    det T φ x z = det T φ y z * det (add T φ y) φ (x-y) z := by
  let v := U (add T φ y) z (x-y)
  have he : v - z • T v = (x-y) + (z * φ v) • y := by
    have hu := solve hy (a:=z) (x-y)
    change v - z • add T φ y v = x-y at hu
    rw [feedback,smul_add,smul_smul,← sub_sub] at hu
    exact sub_eq_iff_eq_add.mp hu
  have hc : φ v = φ (U T z x) - φ (U T z y) + (z * φ v) * φ (U T z y) := by
    have hh := congrArg (fun w : H => φ (U T z w)) he
    simpa only [cancel h,map_add,map_sub,map_smul,smul_eq_mul] using hh
  change 1-z * φ (U T z x) = (1-z * φ (U T z y)) * (1-z * φ v)
  linear_combination z*hc

omit [CompleteSpace H] in
/-- A nonzero vector killed by the shifted operator has a nonzero reading
when T is injective. -/
theorem seen (hin : Function.Injective T) (hu : add T φ y u = 0)
    (hne : u ≠ 0) : φ u ≠ 0 := by
  intro hz
  rw [feedback,hz,zero_smul,add_zero] at hu
  exact hne (hin (hu.trans (map_zero T).symm))

end MathLab.Pole
