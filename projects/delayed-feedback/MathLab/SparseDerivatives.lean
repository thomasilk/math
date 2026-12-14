import MathLab.ThinEntire
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
Arbitrarily long fixed-length blocks of high derivatives that are
simultaneously small defeat every nonconstant exponential factor.
-/
noncomputable section
namespace MathLab
open Complex Topology Set Filter Metric Polynomial

/-- At scale B, each finite block length admits a position in which all
the rescaled derivatives at zero are small. -/
def SmallAt (f : ℂ → ℂ) (B : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ d : ℕ, ∃ n : ℕ, ∀ k ≤ d,
    A * B^n * ‖iteratedDeriv (n+k) f 0‖ < 1

/-- All positive scales are allowed. -/
def SparseJets (f : ℂ → ℂ) : Prop := ∀ B : ℝ, 0 < B → SmallAt f B

variable {f : ℂ → ℂ}

theorem SmallAt.step {B : ℝ} (hs : SmallAt f B) (hB : 0 < B) (hf : Differentiable ℂ f)
    (a : ℂ) : SmallAt (fun z => deriv f z - a * f z) B := by
  intro A hA d
  obtain ⟨n, hn⟩ := hs (A * (1 + ‖a‖)) (by positivity) (d+1)
  refine ⟨n, fun k hk => ?_⟩
  let g := fun z => a * f z
  have hg : Differentiable ℂ g := hf.const_mul a
  change A * B^n * ‖iteratedDeriv (n+k) (deriv f - g) 0‖ < 1
  rw [iteratedDeriv_sub hf.deriv.contDiff.contDiffAt hg.contDiff.contDiffAt,
    ← iteratedDeriv_succ']
  unfold g
  rw [iteratedDeriv_const_mul_field]
  have hu := hn (k+1) (by omega)
  rw [← add_assoc] at hu
  have hv := hn k (by omega)
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ A * B^n)).trans_lt
  rw [norm_mul]
  apply (mul_lt_mul_iff_right₀ (show 0 < 1 + ‖a‖ by positivity)).mp
  linarith [mul_le_mul_of_nonneg_left hv.le (norm_nonneg a)]

theorem jet_exponential (a c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => c * exp (a*z)) = fun z => a^n * (c * exp (a*z)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext z
    have hh := ((((hasDerivAt_id' z).const_mul a).cexp.const_mul c).const_mul (a^n)).deriv
    rw [hh]
    ring

theorem SmallAt.no_exponential (a c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hs : SmallAt (fun z => c * exp (a*z)) ‖a‖⁻¹) : False := by
  have ha' := norm_pos_iff.mpr ha
  have hc' := norm_pos_iff.mpr hc
  obtain ⟨n, hn⟩ := hs ‖c‖⁻¹ (by positivity) 0
  have ht := hn 0 le_rfl
  simp only [add_zero, jet_exponential, mul_zero, exp_zero, mul_one, norm_mul, norm_pow,
    inv_pow] at ht
  field_simp at ht
  linarith

theorem SmallAt.no_factor (P : ℂ[X]) (a : ℂ) (ha : a ≠ 0) (hp : P ≠ 0)
    (hs : SmallAt (fun z => P.eval z * exp (a*z)) ‖a‖⁻¹) : False := by
  by_cases hd : derivative P = 0
  · have he := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd)
    have hc : P.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, map_zero] at he
      exact hp he
    rw [he] at hs
    simp only [eval_C] at hs
    exact SmallAt.no_exponential a _ ha hc hs
  · apply SmallAt.no_factor (derivative P) a ha hd
    have hf : Differentiable ℂ (fun z => P.eval z * exp (a*z)) := by fun_prop
    have he (z : ℂ) :
        deriv (fun w => P.eval w * exp (a*w)) z - a * (P.eval z * exp (a*z)) =
          (derivative P).eval z * exp (a*z) := by
      have hh := ((P.hasDerivAt z).mul ((hasDerivAt_id' z).const_mul a).cexp).deriv
      change deriv (fun w => P.eval w * exp (a*w)) z = _ at hh
      rw [hh]
      ring
    simpa only [he] using hs.step (inv_pos.mpr (norm_pos_iff.mpr ha)) hf a
termination_by P.degree
decreasing_by exact degree_derivative_lt hp

/-- A dichotomy for entire functions combining spatial bounds and Taylor data. -/
theorem Thin.polynomial (hs : Thin f) (hf : Differentiable ℂ f) (hj : SparseJets f)
    (hfin : {z | f z = 0}.Finite) : ∃ P : ℂ[X], ∀ z, f z = P.eval z := by
  obtain ⟨P, a, he⟩ := hs.factor_of_cover hf hfin (fun _ hz => hz)
  by_cases ha : a = 0
  · exact ⟨P, by simpa [ha] using he⟩
  by_cases hp : P = 0
  · exact ⟨0, by simpa [hp] using he⟩
  rw [funext he] at hj
  exact False.elim (SmallAt.no_factor P a ha hp (hj _ (inv_pos.mpr (norm_pos_iff.mpr ha))))

end MathLab
