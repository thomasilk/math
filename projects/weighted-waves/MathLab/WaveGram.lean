module

public import MathLab.WaveIndependent
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! A twice-Gram determinant, with repetitions among its distance labels.
Specializing every label to one produces I plus the all-ones matrix. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Matrix MvPolynomial
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

def labels (x : κ → ℂ) (u : ι → κ) (v : ι → ι → κ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => x (u i)^2 + x (u j)^2 - if i = j then 0 else x (v i j)^2

theorem ones_mul (u : ι → κ) (v : ι → ι → κ) (a : ι → ℂ) (i : ι) :
    (labels (fun _ => 1) u v *ᵥ a) i = a i + ∑ j, a j := by
  change (∑ j, labels (fun _ => 1) u v i j * a j) = _
  calc
    _ = ∑ j, ((if j=i then a j else 0)+a j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp [labels]
        ring
      · simp [labels,h,Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib];simp

theorem ones_det (u : ι → κ) (v : ι → ι → κ) :
    (labels (fun _ => 1) u v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro a b he
  have hh (i : ι) : a i + (∑ j, a j) = b i + ∑ j, b j := by
    simpa only [ones_mul] using congrFun he i
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hh i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hn : (1:ℂ)+Fintype.card ι ≠ 0 := by
    exact_mod_cast (show 1+Fintype.card ι ≠ 0 by omega)
  have heq : (∑ i, a i) = ∑ i,b i := by
    apply mul_left_cancel₀ hn
    rw [add_mul,add_mul,one_mul,one_mul]
    exact hs
  funext i
  exact add_right_cancel (by rw [hh i,heq])

def polyGram (u : ι → κ) (v : ι → ι → κ) : Matrix ι ι (MvPolynomial κ ℚ) :=
  Matrix.of fun i j => X (u i)^2 + X (u j)^2 - if i = j then 0 else X (v i j)^2

theorem gram_eval (x : κ → ℂ) (u : ι → κ) (v : ι → ι → κ) :
    aeval x (polyGram u v).det = (labels x u v).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  change aeval x (polyGram u v i j) = _
  by_cases he : i = j <;> simp [polyGram,labels,he]

theorem gram_ne {x : κ → ℂ} (ha : AlgebraicIndependent ℚ x)
    (u : ι → κ) (v : ι → ι → κ) : (labels x u v).det ≠ 0 := by
  intro he
  rw [← gram_eval] at he
  have hz := algebraicIndependent_iff.mp ha _ he
  apply ones_det u v
  rw [← gram_eval,hz,map_zero]

end MathLab.Waves

