module

public import MathLab.WaveRealize

/-! Each entry may drift by h. An identity matrix of size N multiplied
by N h compensates for that entire error, even in a singular direction. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Matrix
variable {ι : Type} [Fintype ι] {h a : ℝ} {M : Matrix ι ι ℝ}

theorem one_term (hh : 0 ≤ h) (x y b : ℝ) (hb : |b| ≤ h) :
    -(h/2)*(x^2+y^2) ≤ x*(b*y) := by
  have he := mul_le_mul_of_nonneg_right hb (show 0 ≤ |x| * |y| by positivity)
  have hc := two_mul_le_add_sq |x| |y|
  rw [sq_abs,sq_abs] at hc
  have ha := neg_le_abs (x*(b*y))
  rw [abs_mul,abs_mul] at ha
  linarith [mul_le_mul_of_nonneg_left hc hh]

theorem many_terms (h : ℝ) (x : ι → ℝ) :
    (∑ i, ∑ j, -(h/2)*(x i ^ 2 + x j ^ 2)) =
      -(Fintype.card ι*h)*(∑ i,x i ^ 2) := by
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem error_bound (hh : 0 ≤ h) (hb : ∀ i j, |M i j| ≤ h) (x : ι → ℝ) :
    -(Fintype.card ι*h)*(∑ i,x i ^ 2) ≤ star x ⬝ᵥ M *ᵥ x := by
  rw [← many_terms]
  change _ ≤ ∑ i, star (x i) * (∑ j, M i j*x j)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [star_trivial,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => one_term hh _ _ _ (hb i j)

theorem compensate [DecidableEq ι] (hh : 0 ≤ h) (ha : Fintype.card ι*h ≤ a)
    (hs : M.IsHermitian) (hb : ∀ i j, |(M - a • (1 : Matrix ι ι ℝ)) i j| ≤ h) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hs fun x => ?_
  have he := error_bound hh hb x
  have hx : star x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct,sq]
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,hx] at he
  have hp : 0 ≤ ∑ i,x i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right ha hp]

end MathLab.Waves

