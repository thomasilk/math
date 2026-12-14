import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.LinearCombination

/-!
Between two changes of the active set of prime powers the corrected
wave, multiplied by √x, takes the form arc. Concavity turns a pair of
endpoint checks into a lower bound throughout the interval.
-/
noncomputable section
namespace MathLab.Sampling
open Real Set

def arc (α A B x : ℝ) : ℝ :=
  A * x - B - α * ((x - 1) * log x)

theorem arc_concave {α A B : ℝ} (hα : 0 ≤ α) : ConcaveOn ℝ (Ioi 0) (arc α A B) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := Real.convexOn_mul_log.2
    (show x ∈ Ici (0 : ℝ) from (show 0 < x from hx).le) (show y ∈ Ici (0 : ℝ) from (show 0 < y from hy).le)
    ha hb hab
  have h₂ := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul, arc] at h₁ h₂ ⊢
  linear_combination α * (h₁ + h₂) - B * hab

theorem arc_interval {α A B l u δ x : ℝ} (hα : 0 ≤ α) (hl : 0 < l)
    (hδ : 0 ≤ δ) (hx : x ∈ Icc l u)
    (h₁ : δ * √u < arc α A B l) (h₂ : δ * √u < arc α A B u) :
    δ * √x < arc α A B x := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) hδ) ?_
  have hu : 0 < u := (hl.trans_le hx.1).trans_le hx.2
  exact lt_of_lt_of_le (lt_min h₁ h₂) ((arc_concave hα).min_le_of_mem_Icc hl hu hx)

/-- An indexed cover by lower bounds. No disjointness, completeness of
a sieve, or equality assumption on the interior is required. -/
theorem certify_arcs {ι : Type*} {F : ℝ → ℝ} {α δ a b : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (l u A B : ι → ℝ)
    (hc : ∀ x, a ≤ x → x ≤ b → ∃ i, x ∈ Icc (l i) (u i))
    (hl : ∀ i, 0 < l i)
    (h₁ : ∀ i, δ * √(u i) < arc α (A i) (B i) (l i))
    (h₂ : ∀ i, δ * √(u i) < arc α (A i) (B i) (u i))
    (hf : ∀ i x, x ∈ Icc (l i) (u i) → arc α (A i) (B i) x ≤ F x * √x) :
    ∀ x, a ≤ x → x ≤ b → δ < F x := by
  intro x hx hx'
  obtain ⟨i, hi⟩ := hc x hx hx'
  have he := (arc_interval hα (hl i) hδ hi (h₁ i) (h₂ i)).trans_le (hf i x hi)
  exact lt_of_mul_lt_mul_right he (Real.sqrt_nonneg _)

end MathLab.Sampling
