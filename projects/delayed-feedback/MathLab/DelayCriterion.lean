import MathLab.DelayCommon

/-! At zero lower rate of a power, one delayed perturbation suffices. The delay is measured by products of actual operators. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem equivalent (h : lowerRate (T^(d+1)) = 0) :
    ¬ NoMiddle T ↔ ∃ F : H →L[ℂ] H,
      Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
      (∀ j < d, F*T^j*F = 0) ∧ Quasi (T+F) := by
  constructor
  · intro hm
    obtain ⟨x,φ,hx,hf,hz⟩ := from_middle hm
    have ht := quasi_of_pow (lowerRate.quasi h)
    refine ⟨φ.smulRight x, rank_one hx hf,
      fun j _ => (vanish_iff hx hf T j).mpr (hz j), ht.add_of_zero ?_⟩
    intro z
    rw [response, silent ht hz, mul_zero]
  · rintro ⟨F,hr,hz,hp⟩ hm
    obtain ⟨M,⟨hb,he,hc⟩,ht,_⟩ := zero_rate h hr hz hp
    exact (hm M hc ht).elim hb he

theorem square (h : lowerRate (T^2) = 0) :
    ¬ NoMiddle T ↔ ∃ F : H →L[ℂ] H,
      Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 ∧ F^2 = 0 ∧ Quasi (T+F) := by
  rw [equivalent (d := 1) h]
  simp only [Nat.lt_one_iff, forall_eq, pow_zero, mul_one, pow_two]

theorem fixed_square (h : lowerRate (T^2) = 0) {F : H →L[ℂ] H}
    (hr : Module.rank ℂ (LinearMap.range F.toLinearMap) = 1)
    (hz : F^2 = 0) (hp : Quasi (T+F)) :
    ∃ M : Submodule ℂ H, middle M ∧ (∀ y, F y ∈ M) ∧ (∀ y ∈ M, F y = 0) ∧
      ∀ a : ℂ, stable (T+a • F) M := by
  have he : ∀ j < 1, F*T^j*F = 0 := by
    intro j hj
    rw [Nat.lt_one_iff.mp hj, pow_zero, mul_one, ← pow_two, hz]
  obtain ⟨M,hm,ht,hb,hc⟩ := zero_rate (d := 1) h hr he hp
  refine ⟨M,hm,hb,hc,fun a y hy => ?_⟩
  rw [add_apply, smul_apply, hc y hy, smul_zero, add_zero]
  exact ht y hy

end MathLab.Delay
