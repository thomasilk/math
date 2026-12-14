import LCM.Landau
import LCM.Reflect
import Robin1984.GRH.LogDerivative

/-!
Division by the kernel is safe on the open half-strip. Apply the
analytic logarithmic derivative test there, with a real witness halfway across.
-/
noncomputable section
namespace LCM
open RiemannZeta Set Filter MeasureTheory ProbabilityTheory Robin1984.GRH
open scoped Topology


def strip (p : Test) := {s : ℂ | s ∈ plane p ∧ s.re < 1}

theorem strip_open (p : Test) : IsOpen (strip p) :=
  (plane_open p).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem strip_connected (p : Test) : IsPreconnected (strip p) := by
  have he : strip p = Complex.reLm ⁻¹' Ioo p.rate 1 := rfl
  rw [he]
  exact ((convex_Ioo p.rate 1).linear_preimage Complex.reLm).isPreconnected

theorem valid.strip_zero_free {p : Test} (h : valid p) {s : ℂ} (hs : s ∈ strip p) :
    poleFactor s ≠ 0 := by
  let g : ℂ → ℂ := (regular p - transform p) / factor p
  have hg : AnalyticOnNhd ℂ g (strip p) := fun z hz =>
    ((regular_analytic p _ hz.1).sub (transform_analytic (h.right hz.1))).div
      (factor_analytic p _ hz.1) (factor_ne p hz.1 hz.2)
  have heq : EqOn (deriv poleFactor) (poleFactor * g) (strip p) := by
    intro z hz
    change deriv poleFactor z = poleFactor z * ((regular p z - transform p z) / factor p z)
    rw [← mul_div_assoc, eq_div_iff (factor_ne p hz.1 hz.2), mul_comm]
    exact (h.identity (h.right hz.1)).symm
  let w := (p.rate+1)/2
  have hw : (w:ℂ) ∈ strip p := by
    change p.rate < (w:ℂ).re ∧ (w:ℂ).re < 1
    rw [Complex.ofReal_re]
    dsimp only [w]
    constructor <;> linarith [p.upper]
  have hw0 : poleFactor (w:ℂ) ≠ 0 :=
    poleFactor_ne_zero_of_pos_real (by dsimp only [w]; linarith [p.lower])
  exact ne_zero_of_analyticLogDerivative (strip_open p) (strip_connected p)
    (fun z _ => poleFactor_differentiable.analyticAt z) hg
    ⟨_, hw, heq.eventuallyEq_of_mem ((strip_open p).mem_nhds hw)⟩ ⟨_, hw, hw0⟩ hs

theorem valid.zero_free {p : Test} (h : valid p) {s : ℂ} (hs : p.rate < s.re) :
    riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with hz | hz
  · exact riemannZeta_ne_zero_of_one_le_re hz
  · have hn : s ≠ 1 := by rintro rfl; simp at hz
    rw [eq_poleFactor_div hn]
    exact div_ne_zero (h.strip_zero_free ⟨hs, hz⟩) (sub_ne_zero.mpr hn)

theorem converse {N : ℕ} (hg : ∀ n : ℕ, N ≤ n → Questions.Greater n) : RiemannHypothesis := by
  let p : Test := ⟨N+10, 1/2, 1, le_rfl, by norm_num, one_ne_zero⟩
  have h : valid p := by
    intro x hx
    change 1 * deficit x ≤ ((N:ℝ)+10) * x^(1/2:ℝ)
    rw [one_mul, ← Real.sqrt_eq_rpow]
    exact all_deficits hg hx.le
  exact reflect_right (fun _ hs => h.zero_free hs)

end LCM
