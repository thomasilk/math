import MathLab.FrameChoice
import MathLab.FrameRate

/-!
Almost filling a target from a trace lower bound and a second moment.
The parameter D may be smaller than the ambient dimension, for instance
when the measurement ranges lie in one specified target summand.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {ι : Type*} [Fintype ι]

theorem square_trace_le {X : Op} (hX : X.IsPositive) (hY : (1 - X).IsPositive) :
    tr (X^2) ≤ tr X := by
  have he := tr_pair hX hY
  rwa [mul_sub, mul_one, tr_sub, ← sq, sub_nonneg] at he

theorem square_trace_pos {X : Op} (hX : X.IsPositive) (h : 0 < tr X) :
    0 < tr (X^2) := by
  let V := hX.isSymmetric.eigenvectorBasis rfl
  let x := hX.isSymmetric.eigenvalues rfl
  have he (i) : X (V i) = (x i : ℂ) • V i := hX.isSymmetric.apply_eigenvectorBasis _ _
  have h₁ : ∑ i, x i = tr X := by simpa using (trace_diag V he 1).symm
  have h₂ : ∑ i, x i^2 = tr (X^2) := (trace_diag V he 2).symm
  rw [← h₂]
  have hl : 0 ≤ ∑ i, x i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine hl.lt_of_ne fun hz => ?_
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp hz.symm
  rw [← h₁, Finset.sum_eq_zero fun i h' => sq_eq_zero_iff.mp (hi i h')] at h
  exact lt_irrefl _ h

theorem quantitative {p : ι → ℝ} {X : ι → Op} {D n ε δ : ℝ} {t : ℕ}
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1)
    (hX : ∀ i, (X i).IsPositive) (hY : ∀ i, (1 - X i).IsPositive)
    (hD : 0 < D) (hn : 0 < n)
    (hε : 0 ≤ ε) (hε' : 3 * ε ≤ 1)
    (hl : (1-ε)*n ≤ tr (average p X))
    (hu : D * tr ((average p X)^2) ≤ (1+ε)*n^2)
    (ht : (1 - min 1 (n / D)) ^ t ≤ δ) :
    (1 - 3*ε)*(1-δ)*D ≤ (finrank ℂ E : ℝ) - missed p X ⊤ t := by
  have he := average_pos hp hX
  have hf : (1 - average p X).IsPositive := by
    rw [← average_complement _ hnorm]
    exact average_pos hp hY
  have ha := (mul_pos (by linarith : 0 < 1-ε) hn).trans_le hl
  have hb := square_trace_pos he ha
  exact (from_two_bounds hD hn hε hε' ha hb (square_trace_le he hf) hl hu ht).trans
    (coverage hp hnorm hX hY ha hb t)

theorem quantitative_subset {p : ι → ℝ} {X : ι → Op} {D n ε δ : ℝ} {t : ℕ}
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1)
    (hX : ∀ i, (X i).IsPositive) (hY : ∀ i, (1 - X i).IsPositive)
    (hD : 0 < D) (hn : 0 < n)
    (hε : 0 ≤ ε) (hε' : 3 * ε ≤ 1)
    (hl : (1-ε)*n ≤ tr (average p X))
    (hu : D * tr ((average p X)^2) ≤ (1+ε)*n^2)
    (ht : (1 - min 1 (n / D)) ^ t ≤ δ) :
    ∃ s : Finset ι, s.card ≤ t ∧
      (1 - 3*ε)*(1-δ)*D ≤ (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (X i)) : ℝ) := by
  obtain ⟨s, hc, hs⟩ := choose_span hp hnorm (fun i => (hX i).isSymmetric) t
  exact ⟨s, hc,
    (quantitative hp hnorm hX hY hD hn hε hε' hl hu ht).trans hs⟩

end MathLab.Fill
