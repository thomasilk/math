import LCM.Swings

/-!
The statements below refer to Mathlib's standard RiemannHypothesis.
All inputs are exact in the integer tests.
-/
namespace Proof
open Questions

theorem every : Questions.Every := ⟨LCM.forward, fun h => LCM.converse (N := 4) h⟩

theorem eventually : Questions.Eventually :=
  ⟨fun h => ⟨4, LCM.forward h⟩, fun ⟨_, h⟩ => LCM.converse h⟩

theorem cutoff : Questions.Cutoff := LCM.cutoff

theorem tail_all : (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Greater n) ↔ (∀ n : ℕ, 4 ≤ n → Greater n) :=
  eventually.symm.trans every

theorem separation : Questions.Separation := by
  constructor
  · exact fun h n hn => (LCM.separation_iff n).2 (LCM.margin h hn)
  · intro h
    apply LCM.converse (N := 5)
    intro n hn
    rw [LCM.greater_iff, ← sub_pos]
    have hp : 0 ≤ Real.log 2 * (n:ℝ)^2 / 6 := by positivity
    exact hp.trans_lt ((LCM.separation_iff n).1 (h n hn))

theorem sharp : Questions.Sharp := by
  constructor
  · intro h n hn
    apply (LCM.minimum_iff n).2
    have hu := mul_le_mul_of_nonneg_right LCM.fourth.2.le (sq_nonneg (n:ℝ))
    linarith only [hu, LCM.margin h hn]
  · intro h
    apply LCM.converse (N := 5)
    intro n hn
    rw [LCM.greater_iff, ← sub_pos]
    change 0 < LCM.excess n
    have hp := mul_nonneg LCM.fourth.1.le (sq_nonneg (n:ℝ))
    linarith only [hp, (LCM.minimum_iff n).1 (h n hn)]

theorem swings : Questions.Swings := LCM.swings

#print axioms every
#print axioms eventually
#print axioms cutoff
#print axioms tail_all
#print axioms separation
#print axioms sharp
#print axioms swings
#print axioms LCM.oscillate

end Proof
