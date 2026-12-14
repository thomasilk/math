import MathLab.FrameTrace
import Mathlib.Tactic.NoncommRing

/-!
For positive B and an orthogonal projection P, replacing the middle
occurrence of P with the identity increases tr(P B P B^k). The proof
expands a commutator with B^k into k positive trace contributions.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

private theorem commutator (B P : Op) (hB : B.IsPositive) (k l : ℕ) :
    0 ≤ tr ((B * P - P * B).adjoint * B ^ l * (B ^ k * P - P * B ^ k)) := by
  induction k generalizing l with
  | zero => simp [tr_zero]
  | succ k ih =>
    let C := B * P - P * B
    have hc : (C.adjoint * B ^ l * C).IsPositive :=
      (pos_pow hB l).adjoint_conj C
    have he : B ^ (k+1) * P - P * B ^ (k+1) =
        B * (B ^ k * P - P * B ^ k) + C * B ^ k := by
      unfold C
      rw [pow_succ']
      noncomm_ring
    rw [he, mul_add, tr_add, ← mul_assoc, mul_assoc (adjoint _), ← pow_succ, ← mul_assoc]
    exact add_nonneg (ih (l+1)) (tr_pair hc (pos_pow hB k))

theorem compression {B P : Op} (hB : B.IsPositive)
    (hp : P.adjoint = P) (hP : P * P = P) (k : ℕ) :
    tr (P * B * P * B ^ k) ≤ tr (P * B ^ (k+1)) := by
  have hc := commutator B P hB k 0
  rw [pow_zero, mul_one, map_sub, adj_mul, adj_mul, hp, hB.adjoint_eq,
    sub_mul, mul_sub, mul_sub, tr_sub, tr_sub, tr_sub] at hc
  have h₁ : tr (P * B * (B ^ k * P)) = tr (P * B ^ (k+1)) := by
    rw [← mul_assoc, tr_cycle, ← mul_assoc, hP, mul_assoc, pow_succ']
  have h₂ : tr (P * B * (P * B ^ k)) = tr (P * B * P * B ^ k) := by
    rw [← mul_assoc]
  have h₃ : tr (B * P * (B ^ k * P)) = tr (P * B * P * B ^ k) := by
    rw [← mul_assoc, tr_cycle, ← mul_assoc]
  have h₄ : tr (B * P * (P * B ^ k)) = tr (P * B ^ (k+1)) := by
    rw [← mul_assoc, mul_assoc B P P, hP, tr_cycle, ← pow_succ, tr_comm]
  linarith only [hc, h₁, h₂, h₃, h₄]

end MathLab.Fill
