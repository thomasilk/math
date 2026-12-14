module

public import Questions
public import MathLab.WaveDirect
public import MathLab.WaveUnbounded

/-! Connect the independent statement file to the supporting lemmas. -/

@[expose] public section
noncomputable section
namespace Proof

open MathLab MathLab.Waves Complex

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem test_eq (k : ℕ) (u v : E) :
    Questions.test k u v = ballValue k (u-v) := plane_test k u v

theorem mix_eq (l : ℕ) (a b c : ℝ) (u v : E) :
    Questions.mixture l a b c u v = blend l a b c (u-v) := by
  unfold Questions.mixture
  simp only [show @Questions.wave E _ _ = @plane E _ _ from rfl,plane_product]
  rfl
end

theorem P_eq (n : ℕ) (x : ℂ) : Questions.P n x = P n x := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Questions.P,P]
  | one => rw [Questions.P,P]
  | more n h₀ h₁ => rw [Questions.P,P_step,h₀,h₁]

theorem slice : Questions.Slice := by
  intro E _ _ _ _ _ m hd k u v
  rw [test_eq,ball_test hd]
  exact (line_test _ _).symm

theorem equation : Questions.Equation := by
  intro n r hr
  rw [P_eq,P_eq]
  exact (line_test _ _).trans (slice_test (mul_ne_zero twoI_ne (ofReal_ne_zero.mpr hr.ne')) _)

theorem spacing : Questions.Spacing := by
  intro n R hR
  obtain ⟨r,h,g,p⟩ := find_root n hR
  exact ⟨r,h,g,(line_test _ _).mpr p⟩

theorem approximation : Questions.Approximation := by
  intro ι E F _ _ _ _ _ _ _ _ m hd hc w k hs ε he
  simp only [test_eq]
  exact shape hd hc w k hs he

theorem every_pattern : Questions.EveryPattern := by
  intro ι E _ _ _ _ _ m hd hc k hs
  unfold Questions.feasible
  simp only [test_eq]
  exact realization hd hc k hs

theorem three_powers : Questions.ThreePowers := by
  intro E _ _ _ _ _ m hd u v h
  simp only [mix_eq]
  apply blended hd
  have he : threshold m = Real.sqrt ((2*m+3 : ℝ)*(2*m+5)) := by
    unfold threshold
    congr 1
    have hn := (B_pos (m+1)).ne'
    rw [div_eq_iff hn]
    unfold A B
    push_cast
    ring
  rwa [he]

theorem infinite_family : Questions.InfiniteFamily := by
  intro E _ _ _ _ _ m hd
  simp only [mix_eq]
  exact many hd

theorem two_powers : Questions.TwoPowers := by
  intro E _ _ _ _ _ hd
  simp only [mix_eq]
  exact two_only hd

theorem twisted_roots (δ : Questions.Discrepancy) : Questions.TwistedRoots := by
  intro ι z n hn hz hs
  simp only [P_eq] at hz
  exact independent δ hz hn hs

theorem positive_roots (δ : Questions.Discrepancy) : Questions.PositiveRoots := mix δ

theorem unique_power (δ : Questions.Discrepancy) : Questions.UniquePower := by
  intro E _ _ _ _ _ m hd hm k l u v p q h g he
  rw [test_eq] at h g
  exact ball_index δ hd hm h g he

theorem upper (δ : Questions.Discrepancy) : Questions.Upper := by
  intro ι E _ _ _ _ _ m hd hm w h
  simp only [test_eq] at h
  exact finite_bound δ hd hm w h

theorem affinely_independent (δ : Questions.Discrepancy) : Questions.Affine := by
  intro ι E _ _ _ _ _ m hd hm w h
  simp only [test_eq] at h
  exact affine δ hd hm w h

theorem exact_criterion (δ : Questions.Discrepancy) : Questions.ExactCriterion := by
  intro ι E _ _ _ _ _ m hd hm k
  unfold Questions.feasible
  simp only [test_eq]
  exact criterion δ hd hm k

theorem maximum (δ : Questions.Discrepancy) : Questions.Maximum := by
  intro E _ _ _ _ _ m hd hm k
  constructor
  · exact every_pattern hd ⟨Function.Embedding.refl _⟩ (fun _ _ => k) (fun _ _ => rfl)
  · rintro N ⟨w,hw⟩
    obtain ⟨e⟩ := upper δ hd hm w (fun i j h => ⟨k,hw i j h⟩)
    simpa using Fintype.card_le_of_injective e e.injective

#print axioms slice
#print axioms equation
#print axioms spacing
#print axioms approximation
#print axioms every_pattern
#print axioms three_powers
#print axioms infinite_family
#print axioms two_powers
#print axioms twisted_roots
#print axioms positive_roots
#print axioms unique_power
#print axioms upper
#print axioms affinely_independent
#print axioms exact_criterion
#print axioms maximum

end Proof
