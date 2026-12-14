import MathLab.FrameRetain

/-! The concentration bound and the number of copies can be chosen independently. -/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

variable {ι : Type*} [Fintype ι] {a c m r L q : ℝ}

/-- Select ranges from an arbitrary weighted family. L is any certified
lower bound on the effective rank and Lq is a guaranteed mass. -/
theorem proportion {p : ι → ℝ} {C : ι → S →ₗ[ℂ] E}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (W : Submodule ℂ E) (hw : ∀ i, LinearMap.range (C i) ≤ W)
    (H : AdmissibleRate a c m r) (R : Submodule ℂ S)
    (hD : 0 < (finrank ℂ W : ℝ)) (hn : 0 < (finrank ℂ S : ℝ))
    (hR : (finrank ℂ S : ℝ) - finrank ℂ R ≤ (a-c)*finrank ℂ S)
    (hl : ∀ i, LowerOnRestrictions (C i) (1-a))
    (hu : (finrank ℂ W : ℝ) * tr ((average p fun i => C i ∘ₗ (C i).adjoint)^2) ≤
      m*(finrank ℂ S : ℝ)^2)
    (hL : 0 ≤ L) (hcap : L ≤ max (r * finrank ℂ W) (c * finrank ℂ S))
    (hq : q ≤ 1) (hm : L*q ≤ c * finrank ℂ S) (t : ℕ) :
    ∃ s : Finset ι, s.card ≤ t ∧
      L * (1 - (1 - q)^t) ≤ (finrank ℂ ↥(⨆ i ∈ s, R.map (C i)) : ℝ) := by
  choose X hx hy hdom hr hmass using fun i => retained (hl i) R hR
  let Y := fun i => C i ∘ₗ (C i).adjoint
  have ha := average_pos hp hx
  have hb : (1 - average p X).IsPositive := by
    rw [← average_complement _ hs]
    exact average_pos hp hy
  have hd : (average p Y - average p X).IsPositive := by
    rw [show average p Y - average p X = average p (fun i => Y i - X i) by
      simp only [average, smul_sub, Finset.sum_sub_distrib]]
    exact average_pos hp hdom
  have hw' : ∀ i, LinearMap.range (Y i) ≤ W := fun i =>
    (LinearMap.range_comp_le_range _ _).trans (hw i)
  have hc := mean_lower hp hs hmass
  have hc' : a * finrank ℂ S ≤ tr (average p Y) :=
    mean_lower hp hs (fun i => full_mass (hl i))
  have he := effective W H hD hn ha
    (average_pos hp (fun i => isPositive_self_comp_adjoint (C i))) hd
    (mean_support W hw') hc hc' hu
  have hpos := (mul_pos H.positive hn).trans_le hc
  have hpos' := square_trace_pos ha hpos
  have hle := square_trace_le ha hb
  have hsq : L * tr ((average p X)^2) ≤ (tr (average p X))^2 := by
    rcases le_max_iff.mp hcap with h | h
    · exact (mul_le_mul_of_nonneg_right h hpos'.le).trans he
    · rw [sq (tr _)]
      exact mul_le_mul (h.trans hc) hle hpos'.le hpos.le
  obtain ⟨s,hs',hlt⟩ := coverage_subset hp hs hx hy hpos hpos' t
  refine ⟨s,hs', (lower_rate hpos hpos' hle hL hq (hm.trans hc) hsq t).trans
    (hlt.trans ?_)⟩
  apply Nat.cast_le.mpr
  apply Submodule.finrank_mono
  exact iSup₂_mono fun i _ => hr i

end MathLab.Fill
