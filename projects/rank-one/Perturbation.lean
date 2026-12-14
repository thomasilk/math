import FastPowers
import MathLab.RankOne

/-!
A counterexample to Question 1 in A. Tcaciuc, arXiv:1805.03277v2, page 10.
The witness is on the concrete complex Hilbert space ℓ². We use a form of
the tower estimate in C. Badea, arXiv:2612.11974v1, Theorem A(d),
proved in FastPowers via the Anthropic development. The proof of the
analytic step uses only a subsequence of estimates, in contrast with
the hypothesis of Theorem 6.3(ii) in arXiv:2612.04103v2.
-/
open IspMinimal Module Filter Topology
namespace MathLab.Fast

/-- All rank-one perturbations of one quasinilpotent contraction on ℓ²
have infinitely many distinct nonzero eigenvalues. -/
theorem rank_one_perturbations :
    ∃ T : ℓ2 →L[ℂ] ℓ2, NoMiddle T ∧ ‖T‖ ≤ 1 ∧
      Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
      ∀ F : ℓ2 →L[ℂ] ℓ2, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 →
        {c : ℂ | c ≠ 0 ∧ End.HasEigenvalue (T+F).toLinearMap c}.Infinite ∧
        ¬Tendsto (fun n : ℕ => ‖(T+F) ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  obtain ⟨T, hm, ht, hq, q, hs, hb⟩ := exists_fast tiny tiny_pos
  exact ⟨T, hm, ht, hq, fun _ hr =>
    Quasi.rank_one hq ht hs (fun n => (hb n).2) hm ℓ2_not_finiteDimensional hr⟩

/-- The direct negation of the proposed universal existence on ℓ². -/
theorem not_every_quasinilpotent :
    ¬∀ T : ℓ2 →L[ℂ] ℓ2,
      Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) →
      ∃ F : ℓ2 →L[ℂ] ℓ2, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
        Tendsto (fun n : ℕ => ‖(T+F) ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  intro hall
  obtain ⟨T, _, _, hq, bad⟩ := rank_one_perturbations
  obtain ⟨F, hr, hF⟩ := hall T hq
  exact (bad F hr).2 hF

#print axioms rank_one_perturbations
#print axioms not_every_quasinilpotent
end MathLab.Fast
