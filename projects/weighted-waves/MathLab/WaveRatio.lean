module

public import MathLab.WavePade
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Algebraic twists are allowed independently at each point. The formula
for an arbitrary field derivation forces a nonzero response. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

/-- The order index n corresponds to the Bessel order n+1/2.
At a zero of the transform of (1-s²)^n the multiplier is 1. -/
def Resonates (n : ℕ) (x : ℂ) : Prop :=
  x ≠ 0 ∧ ∃ α : ℂ, IsAlgebraic ℚ α ∧ α ≠ 0 ∧ exp x * P n (-x) = α*P n x

variable {x A B α : ℂ} {n : ℕ}

theorem Resonates.ne (h : Resonates n x) : P n x ≠ 0 ∧ P n (-x) ≠ 0 := by
  obtain ⟨hx,α,_,ha,he⟩ := h
  have hn : P n x = 0 ↔ P n (-x) = 0 := by
    rw [← mul_eq_zero_iff_left ha,← he,mul_eq_zero_iff_left (exp_ne_zero x)]
  have hp : P n x ≠ 0 := by
    intro ht
    have hh := adjacent n x
    rw [ht,hn.mp ht,mul_zero,mul_zero,sub_zero] at hh
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hx)
      (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero 2 hx)))) hh.symm
  exact ⟨hp,mt hn.mpr hp⟩

theorem rate_ratio (d : Delta) (hα : IsAlgebraic ℚ α) (ha : α ≠ 0)
    (he : exp x * B = α*A) :
    B*d A - A*d B = A*B*rate d x := by
  have hd := congrArg d he
  rw [d.leibniz,d.leibniz,algebraic_zero d hα,smul_zero,add_zero] at hd
  simp only [smul_eq_mul] at hd
  have hr : d (exp x) = rate d x * exp x :=
    (div_mul_cancel₀ _ (exp_ne_zero x)).symm
  rw [hr] at hd
  apply mul_left_cancel₀ ha
  linear_combination -B*hd + (d B + B*rate d x)*he

theorem Resonates.law (h : Resonates n x) (hn : 0 < n) (d : Delta) :
    P n x * P n (-x) * (d x - rate d x) = (-x^2)^n*d x := by
  obtain ⟨_,α,hα,ha,he⟩ := h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one]
  rw [Nat.succ_eq_add_one] at he
  linear_combination rate_ratio d hα ha he - det_deriv d m x

theorem Resonates.trans (h : Resonates n x) (hn : 0 < n) (hd : Discrepancy) :
    Transcendental ℚ x := by
  intro hi
  obtain ⟨d,hf⟩ := hd (AddMonoidHom.id ℂ)
  have he : d x - rate d x = x := hf x
  have hh := h.law hn d
  rw [he,algebraic_zero d hi,mul_zero] at hh
  exact mul_ne_zero (mul_ne_zero h.ne.1 h.ne.2) h.1 hh

end MathLab.Waves

