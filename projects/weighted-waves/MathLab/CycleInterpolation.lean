module

public import MathLab.CycleTraces
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

variable {ι : Type} [Finite ι] {z : ι → ℂ} {s : ι → ι}

/-- Differentiate the reciprocal powers along a derivation translating every point. -/
theorem reciprocal (hd : Discrepancy) (hs : ∀ i, Step (z i) (z (s i))) (k : ℕ) :
    (fun i => (z (s i))⁻¹ ^ k) ∈ values z := by
  obtain ⟨d, h⟩ := translate hd hs
  cases k with
  | zero =>
    simp only [pow_zero]
    exact ⟨d, h⟩
  | succ k =>
    induction k with
    | zero =>
      have e : (fun i => (z (s i))⁻¹ ^ 1) = rate d ∘ z := by
        funext i
        rw [Function.comp_apply, (hs i).rate_eq, h, one_div, pow_one]
      rw [e]
      exact match_additive hd hs _
    | succ k ih =>
      obtain ⟨e, he⟩ := ih
      have hn : -((k.succ : ℕ) : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr k.succ_ne_zero)
      apply ((values z).smul_mem_iff hn).mp
      have hfun : -((k.succ : ℕ) : ℂ) • (fun i => (z (s i))⁻¹ ^ k.succ.succ) =
          d.toLinearMap.toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom ∘ z := by
        funext i
        change -((k.succ : ℕ) : ℂ) * (z (s i))⁻¹ ^ k.succ.succ = d (e (z i))
        rw [he, d.leibniz_pow, d.leibniz_inv, h, Nat.succ_sub_one, nsmul_eq_mul,
          smul_eq_mul, smul_eq_mul, pow_succ, pow_succ]
        ring
      rw [hfun]
      exact match_additive hd hs _

theorem poly_values (hd : Discrepancy) (hs : ∀ i, Step (z i) (z (s i))) (p : Polynomial ℂ) :
    (fun i => p.eval ((z (s i))⁻¹)) ∈ values z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact (values z).add_mem hp hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    exact (values z).smul_mem a (reciprocal hd hs k)

/-- All observed points with distinct successors can be assigned arbitrary derivatives. -/
theorem freedom (hd : Discrepancy) (hs : ∀ i, Step (z i) (z (s i)))
    (hi : Function.Injective (z ∘ s)) (v : ι → ℂ) : v ∈ values z := by
  classical
  let := Fintype.ofFinite ι
  let u := fun i => (z (s i))⁻¹
  have hu : Function.Injective u := fun _ _ h => hi (inv_injective h)
  let p := Lagrange.interpolate Finset.univ u v
  have he : (fun i => p.eval (u i)) = v :=
    funext fun _ => Lagrange.eval_interpolate_at_node v hu.injOn (Finset.mem_univ _)
  rw [← he]
  exact poly_values hd hs p

theorem update_injective (hd : Discrepancy) (hs : ∀ i, Step (z i) (z (s i)))
    (hi : Function.Injective (z ∘ s)) : Function.Injective (update z s) := by
  apply LinearMap.injective_iff_surjective.mpr
  intro v
  have hv := freedom hd hs hi v
  rw [closed hd hs] at hv
  obtain ⟨w, _, e⟩ := hv
  exact ⟨w, e⟩

end MathLab.ExpCycle

