import Questions
import MathLab.Exceptional

/-! Four conclusions, with definitions kept in a standalone file. -/
namespace Proof
open Questions MathLab Module
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem finite_value (T : X →L[ℂ] X) : finiteValue T := by
  intro h
  exact ⟨Quasi.iff_radius_zero.mp (lowerRate.finite_quasi h), fun x ξ c =>
    lowerRate.finite_value h ξ x c⟩

omit [CompleteSpace X] in
theorem K_eq {T : X →L[ℂ] X} (hT : spectralRadius ℂ T = 0) (F : X →L[ℂ] X) :
    K T F = stability T F := by
  ext a
  simp only [K, MathLab.stability, Set.mem_ofPred, hT, nonpos_iff_eq_zero]

theorem two_point (T : X →L[ℂ] X) : twoPoint T := by
  intro h x ξ α hα
  rw [K_eq ((finite_value T h).1)]
  exact lowerRate.two_iff h ξ x hα

theorem zero_case (T : X →L[ℂ] X) : zeroCase T := by
  intro h
  have ht := Quasi.iff_radius_zero.mp (lowerRate.quasi h)
  refine ⟨ht, ?_, fun x ξ => lowerRate.dichotomy h ξ x⟩
  intro F hr
  rw [K_eq ht]
  exact lowerRate.stability h hr

theorem no_middle (T : X →L[ℂ] X) : noMiddleCorollary T := by
  intro h hi hm F hr
  obtain ⟨hinf, hn⟩ := lowerRate.rank_one h hm hi hr
  refine ⟨fun h' => hn (Quasi.iff_radius_zero.mpr h'), ?_⟩
  apply hinf.mono
  rintro c ⟨hc, he⟩
  obtain ⟨y, hy, hv⟩ := he.exists_hasEigenvector
  exact ⟨hc, y, hv, End.mem_eigenspace_iff.mp hy⟩

#print axioms finite_value
#print axioms two_point
#print axioms zero_case
#print axioms no_middle
end Proof
