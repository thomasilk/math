import MathLab.Resolvent
import MathLab.SparseDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
Derivatives of a scalar observation of the resolvent at the origin.
-/
noncomputable section
namespace MathLab
open Complex Topology Set Filter Metric Polynomial

theorem derivative_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) :
    iteratedDeriv (n+1) (fun z => z * f z) 0 = (n+1 : ℂ) * iteratedDeriv n f 0 := by
  change iteratedDeriv (n+1) (id * f) 0 = _
  rw [iteratedDeriv_mul contDiffAt_id hf.contDiff.contDiffAt, Finset.sum_eq_single 1]
  · simp [iteratedDeriv_id]
  · intro j _ hj
    have hu : iteratedDeriv j (id : ℂ → ℂ) 0 = 0 := by simp [iteratedDeriv_id, hj]
    rw [hu, mul_zero, zero_mul]
  · intro h
    simp at h

theorem positive_derivative_sub {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (c : ℂ) (n : ℕ) :
    iteratedDeriv (n+1) (fun z => f z - c) 0 = iteratedDeriv (n+1) f 0 := by
  change iteratedDeriv (n+1) (f - fun _ => c) 0 = _
  rw [iteratedDeriv_sub hf.contDiff.contDiffAt contDiffAt_const]
  simp [iteratedDeriv_const]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

theorem Quasi.entry_jet (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) (n : ℕ) :
    iteratedDeriv n (entry T φ x) 0 = (n.factorial : ℂ) * φ ((T ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have he : (fun z => entry T φ x z - φ x) = fun z => z * entry T φ (T x) z := by
      ext z
      exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp (h.step φ x z))
    rw [← positive_derivative_sub (h.entry_diff φ x) (φ x), he,
      derivative_shift (h.entry_diff _ _), ih, Nat.factorial_succ, pow_succ, mul_apply_eq_comp]
    push_cast
    ring

theorem Quasi.response_jet (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ) (n : ℕ) :
    iteratedDeriv (n+1) (fun z => response T φ x z - c) 0 =
      ((n+1).factorial : ℂ) * φ ((T ^ n) x) := by
  rw [positive_derivative_sub (h.response_diff φ x)]
  unfold response
  rw [derivative_shift (h.entry_diff _ _), h.entry_jet, Nat.factorial_succ]
  push_cast
  ring

end MathLab
