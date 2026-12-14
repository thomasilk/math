import MathLab.FrameMoments

/-!
Derandomization by conditional expectation. At most t distinct
measurement spaces achieve at least the expected covered dimension.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {ι : Type*} [Fintype ι]

theorem exists_small_choice {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (f : ι → ℝ) : ∃ i, f i ≤ ∑ j, p j * f j := by
  have he : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hn
    exact zero_ne_one hn
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image _ f he
  refine ⟨i, ?_⟩
  calc
    _ = ∑ j, p j * f i := by rw [← Finset.sum_mul, hn, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hp j)

theorem choose_miss {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (X : ι → Op) (V : Submodule ℂ E) (t : ℕ) :
    ∃ s : Finset ι, s.card ≤ t ∧
      (finrank ℂ ↥(V ⊓ ⨅ i ∈ s, LinearMap.ker (X i)) : ℝ) ≤ missed p X V t := by
  classical
  induction t generalizing V with
  | zero => exact ⟨∅, le_rfl, by simp [missed]; exact Submodule.finrank_mono inf_le_left⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ := exists_small_choice hp hn
      (fun i => missed p X (V ⊓ LinearMap.ker (X i)) t)
    obtain ⟨s, hs, hd⟩ := ih (V ⊓ LinearMap.ker (X i))
    refine ⟨insert i s, (Finset.card_insert_le ..).trans (Nat.succ_le_succ hs), ?_⟩
    rw [Finset.iInf_insert, ← inf_assoc, missed]
    exact hd.trans hi

theorem choose_span {p : ι → ℝ} {X : ι → Op}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hs : ∀ i, (X i).IsSymmetric) (t : ℕ) :
    ∃ s : Finset ι, s.card ≤ t ∧
      (finrank ℂ E : ℝ) - missed p X ⊤ t ≤
        (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (X i)) : ℝ) := by
  obtain ⟨s, hc, h⟩ := choose_miss hp hn X ⊤ t
  refine ⟨s, hc, ?_⟩
  rw [top_inf_eq] at h
  let V := ⨆ i ∈ s, LinearMap.range (X i)
  have he : Vᗮ = ⨅ i ∈ s, LinearMap.ker (X i) := by
    unfold V
    rw [iSup_subtype', iInf_subtype', ← Submodule.iInf_orthogonal]
    exact iInf_congr fun i => (hs i.val).orthogonal_range
  rw [← he] at h
  have hr : (finrank ℂ V : ℝ) + finrank ℂ Vᗮ = finrank ℂ E := by
    exact_mod_cast V.finrank_add_finrank_orthogonal
  change _ ≤ (finrank ℂ V : ℝ)
  linarith only [h, hr]

theorem coverage_subset {p : ι → ℝ} {X : ι → Op}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hX : ∀ i, (X i).IsPositive) (hY : ∀ i, (1 - X i).IsPositive)
    (ha : 0 < tr (average p X)) (hb : 0 < tr ((average p X)^2)) (t : ℕ) :
    let a := tr (average p X)
    let b := tr ((average p X)^2)
    ∃ s : Finset ι, s.card ≤ t ∧
      a^2 / b * (1 - (1 - b / a) ^ t) ≤
        (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (X i)) : ℝ) := by
  obtain ⟨s, hc, hs⟩ := choose_span hp hn (fun i => (hX i).isSymmetric) t
  exact ⟨s, hc, (coverage hp hn hX hY ha hb t).trans hs⟩

end MathLab.Fill
