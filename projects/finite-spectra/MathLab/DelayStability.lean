import MathLab.DelayCommon

/-! One omitted response value gives every admissible scalar update. A nonconstant monomial exponent gives exactly the two scalars zero and one. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem power_exp {b : ℂ} (h : Quasi T)
    (hu : ∀ z, response T φ x z = 1 - exp (-b*z^(d+1))) :
    Quasi (T+φ.smulRight x) ∧
    (b = 0 → stability T (φ.smulRight x) = Set.univ) ∧
    (b ≠ 0 → stability T (φ.smulRight x) = {0,1}) := by
  have hp : Quasi (T+φ.smulRight x) := by
    apply h.add_iff.mpr
    intro z
    rw [hu]
    exact fun he => exp_ne_zero _ (sub_eq_self.mp he)
  refine ⟨hp, ?_, ?_⟩
  · intro hb
    apply Set.eq_univ_of_forall
    intro a
    rw [h.stability_iff]
    intro z
    simp [hu, hb]
  intro hb
  ext a
  rw [h.stability_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hk
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    by_contra hn
    have hc : 1 - 1/a ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq ha).mp (Ne.symm hn)))
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (log (1 - 1/a) / -b) (Nat.succ_pos d)
    apply hk z
    rw [hu, hz, mul_div_cancel₀ _ (neg_ne_zero.mpr hb), exp_log hc, sub_sub_cancel]
    field_simp
  · rintro (rfl | rfl) z
    · simp
    rw [one_mul]
    exact h.add_iff.mp hp z

theorem stability_cases (h : lowerRate (T^(d+1)) ≠ ⊤)
    (hz : ∀ j < d, φ ((T^j) x) = 0) (hp : Quasi (T+φ.smulRight x)) :
    stability T (φ.smulRight x) = if φ ((T^d) x) = 0 then Set.univ else {0,1} := by
  obtain ⟨_,he,hu⟩ := power_exp (quasi_of_pow (lowerRate.finite_quasi h)) (normal h hz hp).1
  split
  · exact he ‹_›
  · exact hu ‹_›

end MathLab.Delay
