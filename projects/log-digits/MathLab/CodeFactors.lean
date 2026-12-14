module

public import MathLab.CodeWeights
public import MathLab.DepthLevels

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Complex ElPaths
variable {t : ℂ}

/-- First adjoin exponentials alone. -/
abbrev H := height Numbers

theorem outside_numbers (hd : Discrepancy) (ht : t ∈ Numbers) (hn : t ≠ 0) :
    exp t ∉ Numbers :=
  fun h => hn ((numbers_rigid.domain hd t).mpr ⟨ht,h⟩)

theorem one_exp (hd : Discrepancy) (ht : t ∈ Numbers) (hn : t ≠ 0) :
    AlgebraicIndependent Numbers (fun _ : Unit => exp t) := by
  apply algebraicIndependent_unique_type_iff.mpr
  exact fun h => outside_numbers hd ht hn (numbers_full _ h)

/-- The factor left by subtracting digit k with offset two. -/
def factor (k : ℕ) := exp (-(k+2 : ℂ))

theorem factor_mem (k : ℕ) : factor k ∈ H 1 := by
  apply exp_stage (N := Numbers.toSubmodule)
  exact Numbers.neg_mem (Numbers.add_mem (natCast_mem _ _) (ofNat_mem _ _))

theorem factors (hd : Discrepancy) : LinearIndependent ℚ factor := by
  have hi := one_exp hd (t := -1) (Numbers.neg_mem (one_mem _)) (neg_ne_zero.mpr one_ne_zero)
  let m (k : ℕ) := Finsupp.single () (k+2)
  have hm : Function.Injective m := by
    intro k j h
    simpa [m] using DFunLike.congr_fun h ()
  have h := lift_monomials hi m hm (by intro k; simp [m])
  have he (k : ℕ) : (m k).prod (fun _ n => exp (-1) ^ n) = factor k := by
    unfold m
    rw [Finsupp.prod_single_index (by simp)]
    rw [← exp_nat_mul,factor,Nat.cast_add,Nat.cast_ofNat,mul_neg_one]
  simp_rw [he] at h
  exact LinearIndependent.of_comp Numbers.toSubmodule.mkQ h

theorem root_free (hd : Discrepancy) (ht : t ∈ Numbers) (hn : t ≠ 0) :
    AlgebraicIndependent (H 1) (fun _ : Unit => exp (exp t)) := by
  have hh : exp t ∈ H 1 := exp_stage (N := Numbers.toSubmodule) ht
  have hl := (one_exp hd ht hn)
  have hu : IndependentMod Numbers.toSubmodule (fun _ : Unit => exp t) := affine hl
  exact numbers_rigid.rise.exponentials hd (fun _ => hh) hu

end MathLab.LogCode

