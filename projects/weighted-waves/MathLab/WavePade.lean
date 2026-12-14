module

public import MathLab.CycleDerivative

/-! Recurrences for the diagonal Padé polynomials of exp.
We use only polynomial identities. No analytic differentiation here. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

def P : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, x => 2+x
  | n+2, x => (4*(n:ℂ)+6)*P (n+1) x + x^2*P n x

theorem P_step (n : ℕ) (x : ℂ) :
    P (n+2) x = (4*(n:ℂ)+6)*P (n+1) x + x^2*P n x := by rw [P]

theorem adjacent (n : ℕ) (x : ℂ) :
    P (n+1) x * P n (-x) - P (n+1) (-x) * P n x = 2*x*(-x^2)^n := by
  induction n with
  | zero => simp [P]; ring
  | succ n ih =>
    rw [P_step,P_step n (-x),pow_succ (-x^2)]
    linear_combination -x^2*ih

theorem differential (d : Delta) (n : ℕ) (x : ℂ) :
    2*x*d (P n x) = ((x+4*n+2)*P n x - P (n+1) x)*d x ∧
    2*d (P (n+1) x) = (P (n+1) x - x*P n x)*d x := by
  induction n with
  | zero =>
    have hh : d (2:ℂ) = 0 := by simpa using d.map_natCast 2
    simp [P,hh,add_comm]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := ih
    rw [P_step,Nat.cast_succ]
    constructor
    · linear_combination x*hr
    · have he : d (4*(n:ℂ)+6) = 0 := by simpa using d.map_natCast (4*n+6)
      rw [map_add,d.leibniz,he,smul_zero,add_zero,d.leibniz,sq,d.leibniz]
      simp only [smul_eq_mul]
      linear_combination (4*(n:ℂ)+6)*hr + x*hl

theorem det_deriv (d : Delta) (n : ℕ) (x : ℂ) :
    P (n+1) (-x)*d (P (n+1) x) - P (n+1) x*d (P (n+1) (-x)) =
      (P (n+1) x * P (n+1) (-x) - (-x^2)^(n+1))*d x := by
  have hf := (differential d n x).2
  have hg := (differential d n (-x)).2
  rw [map_neg] at hg
  rw [pow_succ]
  linear_combination P (n+1) (-x)/2*hf - P (n+1) x/2*hg + x*d x/2*adjacent n x

end MathLab.Waves

