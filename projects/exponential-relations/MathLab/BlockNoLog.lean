module

public import MathLab.BlockEigen

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Rates
variable {d : Delta} {x y t : ℂ}

/-- Algebraic dependence is incompatible with the differential
equation Dx=Dy/y, unless both sides vanish. -/
theorem no_exact (ht : Transcendental ℚ t)
    (hx : IsAlgebraic (Algebra.adjoin ℚ ({t} : Set ℂ)) x)
    (hy : IsAlgebraic (Algebra.adjoin ℚ ({t} : Set ℂ)) y)
    (hn : y ≠ 0) (he : d x = d y / y) : d x = 0 := by
  by_contra h
  have h0 : Transcendental ℚ x := by
    intro ha
    exact h (Outer.numbers_le (full_constants d) (mem_algebraicClosure_iff.mpr ha))
  have h1 : IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) t :=
    IsAlgebraic.adjoin_singleton (A := ℂ) (B := ℂ) ht h0 hx
  have h2 : IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) y :=
    IsAlgebraic.adjoin_of_forall_isAlgebraic (fun z hz =>
      (Set.mem_singleton_iff.mp hz.1).symm ▸ h1) hy
  let D : Delta := (d x)⁻¹ • d
  have hx1 : D x = 1 := inv_mul_cancel₀ h
  have hy1 : D y = y := by
    change (d x)⁻¹ * d y = y
    rw [(div_eq_iff hn).mp he.symm,inv_mul_cancel_left₀ h]
  exact no_relation hx1 hy1 hn h2

theorem alg_zpow {R : Subalgebra ℚ ℂ} (hx : IsAlgebraic R x) (n : ℤ) :
    IsAlgebraic R (x^n) := by
  cases n with
  | ofNat m => simpa using hx.pow m
  | negSucc m => rw [zpow_negSucc];exact (hx.pow _).inv

theorem zpow_rate (d : Delta) (hx : x ≠ 0) (k : ℤ) :
    d (x^k) / x^k = (k : ℂ) * (d x / x) := by
  rw [d.leibniz_zpow,zpow_sub₀ hx,zpow_one,zsmul_eq_mul,smul_eq_mul]
  have hn := zpow_ne_zero k hx
  field_simp

/-- Choose an integral annihilator of two rational speeds. -/
theorem integers {a b : ℚ} (ha : a ≠ 0) :
    ∃ n m : ℤ, m ≠ 0 ∧ (n : ℂ) * (a : ℂ) - (m : ℂ) * (b : ℂ) = 0 := by
  refine ⟨b.num * a.den,a.num * b.den,mul_ne_zero (Rat.num_ne_zero.mpr ha)
    (Int.natCast_ne_zero.mpr b.den_ne_zero),?_⟩
  have hu : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  have hv : (b.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
  rw [Rat.cast_def a,Rat.cast_def b,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  field_simp
  ring

end Rates

end MathLab.Blocks

