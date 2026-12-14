import Questions
import Cosine
import MathLab.SignedWindow

namespace Proof
open Questions MathLab.Window Real Set

private theorem as_cos (k M : ℝ) : cosine k M = profile k M := by
  ext x
  simp only [cosine, profile, speed, sub_zero]
  rfl

private theorem as_bump (k c : ℝ) {M : ℝ} (hm : 0 ≤ M) :
    clipped k M c = bump k M c := by
  ext x
  unfold clipped
  split_ifs with h
  · exact (bump_inside hm h).symm
  · exact (bump_outside hm (le_of_not_ge h)).symm

private theorem as_dev (k : ℝ) (f : ℝ → ℝ) : dev k f = deviation k f := by
  rw [dev, as_cos]
  rfl

/-- Uses the original cFun and upstream evaluation at vStar. -/
theorem paper : paperScore := by
  intro w hw h1 f hf
  refine ⟨cFun_optimal hf hw h1, ?_⟩
  intro he
  rw [as_cos]
  apply cFun_rigid hf hw h1
  exact he.trans (Zeta23.ThmD.cFun_vStar hw h1)

theorem stability (w k : ℝ) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π) :
    sharpStability w k := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rw [as_dev]
    refine ⟨?_, fun hm => ?_, ?_⟩
    · exact le_sub_iff_add_le'.mpr (cost_stable hf hkw hk hπ)
    · exact le_sub_iff_add_le'.mpr (cost_balanced hf hkw hk hπ hm)
    · exact le_sub_iff_add_le'.mpr (cost_imbalance hf hkw hk hπ)
  · intro M
    obtain ⟨hf, hm, hd, he⟩ := first_mode hkw hk hπ M (by norm_num : (1:ℝ) ≠ 0)
    refine ⟨wave k M π 1, hf, hm, ?_⟩
    rw [as_dev, gap, show m (wave k M π 1) = M from hm]
    exact ⟨hd, sub_eq_of_eq_add' he⟩
  · intro M
    obtain ⟨hf, hm, hm', hd, he⟩ := second_mode hkw hk hπ M (by norm_num : (1:ℝ) ≠ 0)
    refine ⟨wave k M (2*π) 1, hf, hm, hm', ?_⟩
    rw [as_dev, gap, show m (wave k M (2*π) 1) = M from hm]
    exact ⟨hd, sub_eq_of_eq_add' he⟩

/-- Exact optimum and all optimizers on either side of the transition. -/
theorem nonnegative (w k M : ℝ) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hm : 0 < M) :
    (k < π → low w k M) ∧ (π ≤ k → high w k M) := by
  constructor
  · intro hπ
    unfold low
    rw [as_cos]
    refine ⟨⟨profile_cont _ _, mass_profile (sin_hi hk hπ) M, profile_nonneg hm.le hk hπ⟩, ?_⟩
    rintro f ⟨hf, h, _⟩
    rw [← h]
    exact ⟨cost_lower hf hkw hk hπ, low_equality hf hkw hk hπ⟩
  · intro hπ
    unfold high
    simp only [as_bump _ _ hm.le, ← fits_iff hk]
    refine ⟨⟨bump_cont _ _ _, mass_bump (fits_center hπ) hm.le,
      fun x _ => bump_nonneg hk.le _ _ x⟩, ?_⟩
    rintro f ⟨hf, h, hp⟩
    have hm' : 0 < mass f := by change 0 < m f; rw [h]; exact hm
    rw [← h]
    exact ⟨cost_cap_lower hf hp hkw, high_equality hf hp hm' hkw hk⟩

theorem at_transition (w : ℝ) (hw : π^2 = 2*w^2) : critical w := by
  intro f hf
  rw [as_cos]
  exact ⟨critical_lower hf hw, critical_equality hf hw⟩

theorem above_transition (w k : ℝ) (hkw : k^2 = 2*w^2) (hπ : π < k) : noLowerBound w :=
  signed_unbounded hkw hπ

#print axioms paper
#print axioms stability
#print axioms nonnegative
#print axioms at_transition
#print axioms above_transition

end Proof

