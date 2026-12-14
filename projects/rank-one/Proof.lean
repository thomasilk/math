import Question
import Perturbation

/-! The two standalone claims in terms of Mathlib's spectral radius. -/
namespace Proof
open Question Filter Topology Module

theorem radius_iff (T : L2 →L[ℂ] L2) :
    spectralRadius ℂ T = 0 ↔
      Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  constructor
  · intro he
    rw [he] at h
    have hu := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa only [Function.comp_def, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hu
  · intro ht
    simpa using tendsto_nhds_unique h (ENNReal.tendsto_ofReal ht)

theorem example_on_l2 : counterexample := by
  obtain ⟨T, hm, ht, hq, bad⟩ := MathLab.Fast.rank_one_perturbations
  refine ⟨T, ht, (radius_iff T).mpr hq, hm, fun F hr => ?_⟩
  obtain ⟨hinf, hbad⟩ := bad F hr
  refine ⟨fun h => hbad ((radius_iff _).mp h), ?_⟩
  apply hinf.mono
  rintro c ⟨hc, he⟩
  obtain ⟨y, hy, hn⟩ := he.exists_hasEigenvector
  exact ⟨hc, y, hn, End.mem_eigenspace_iff.mp hy⟩

theorem negative_answer : ¬universal := by
  let _ : TopologicalSpace.SeparableSpace L2 := IspMinimal.ℓ2_separable
  intro hall
  obtain ⟨T, _, ht, _, bad⟩ := example_on_l2
  obtain ⟨F, hr, hf⟩ := hall L2 IspMinimal.ℓ2_not_finiteDimensional T ht
  exact (bad F hr).1 hf

#print axioms example_on_l2
#print axioms negative_answer
end Proof
