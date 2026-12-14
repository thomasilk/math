module

public import MathLab.CodeBlocks
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.Finite

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function Polynomial Filter
variable {b : ℕ → ℕ} {m : ℕ} {t : ℝ}

theorem large_nonzero {p : Polynomial ℂ} (hp : p ≠ 0) : ∀ᶠ n : ℕ in atTop, p.eval (n : ℂ) ≠ 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact ((Nat.cast_injective (R := ℂ)).tendsto_cofinite).eventually
    (eventually_eval_ne_zero_cofinite hp)

/-- Beyond one common cutoff, a successful prediction of any possible next
digit must actually be a polynomial identity for that block. -/
theorem valid_forever (hb : (Set.range b).Finite)
    (P Q : (Fin m → Set.range b) → Polynomial ℂ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Fin m → Set.range b, ∀ z : Set.range b,
      (P w).eval (n : ℂ) = (Q w).eval (n : ℂ) * (z.val : ℂ) →
        P w = Q w * C (z.val : ℂ) := by
  let _ := hb.to_subtype
  apply eventually_all.mpr
  intro w
  apply eventually_all.mpr
  intro z
  by_cases h : P w = Q w * C (z.val : ℂ)
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [large_nonzero (sub_ne_zero.mpr h)] with n hn
  rw [eval_sub,eval_mul,eval_C] at hn
  exact fun he => False.elim (hn (sub_eq_zero.mpr he))

/-- If the next digit of a stream over a finite alphabet is eventually given
by a rational function of the time, selected according to a fixed-size
block, the stream is eventually periodic. -/
theorem forces_cycle (hb : (Set.range b).Finite)
    (P Q : (Fin m → Set.range b) → Polynomial ℂ)
    (h : ∀ᶠ n : ℕ in atTop, (Q (view b m n)).eval (n : ℂ) ≠ 0 ∧
      (P (view b m n)).eval (n : ℂ) = (Q (view b m n)).eval (n : ℂ) * (b (n+m) : ℂ)) :
    Repeats b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (valid_forever hb P Q))
  apply finite_memory hb m N
  intro i j hi hj he
  have hh (n : ℕ) (hn : N ≤ n) : P (view b m n) = Q (view b m n) * C (b (n+m) : ℂ) :=
    (hN n hn).2 _ ⟨_,Set.mem_range_self _⟩ (hN n hn).1.2
  have he' := hh i hi
  rw [he,hh j hj] at he'
  have hn : Q (view b m j) ≠ 0 := fun hq => (hN j hj).1.1 (by rw [hq,eval_zero])
  exact Nat.cast_injective (R := ℂ) (C_injective (mul_left_cancel₀ hn he').symm)

/-- In particular, even polynomial time-dependent linear recurrences fail. -/
theorem no_recurrence (hd : Discrepancy) (h : Names b t) (ht : (t : ℂ) ∈ Liouvillian)
    (p : Fin m → Polynomial ℂ) {q : Polynomial ℂ} (hq : q ≠ 0) :
    ¬ (∀ᶠ n : ℕ in atTop, (∑ i : Fin m, (p i).eval (n : ℂ) * (b (n+i.val) : ℂ)) =
      q.eval (n : ℂ) * (b (n+m) : ℂ)) := by
  intro hh
  apply never_repeats hd h ht
  apply forces_cycle (alphabet h)
    (fun w : Fin m → Set.range b => ∑ i : Fin m, p i * C ((w i).val : ℂ)) (fun _ => q)
  filter_upwards [hh,large_nonzero hq] with n hn hz
  simp only [eval_finsetSum,eval_mul,eval_C,view]
  exact ⟨hz,hn⟩

end MathLab.LogCode

