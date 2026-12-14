import MathLab.FrameMass
import MathLab.FrameTarget

/-!
A finite family of arbitrary linear maps, possibly with large singular
values. Only an average lower bound on the clipped mass is used.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

variable {ι : Type*} [Fintype ι]

theorem tr_square_mono {X Y : Op} (h : X.IsPositive) (h' : (Y-X).IsPositive) :
    tr (X ^ 2) ≤ tr (Y ^ 2) := by
  have hh : Y.IsPositive := by simpa using h'.add h
  have h₁ := tr_pair h h'
  have h₂ := tr_pair h' hh
  rw [mul_sub, tr_sub] at h₁
  rw [sub_mul, tr_sub] at h₂
  rw [sq, sq]
  exact (sub_nonneg.mp h₁).trans (sub_nonneg.mp h₂)

theorem tr_square_compress {Y : Op} (h : Y.IsPositive) (W : Submodule ℂ E) :
    tr ((proj W * Y * proj W) ^ 2) ≤ tr (Y ^ 2) := by
  have hc := compression h (proj_adj W) (proj_sq W) 1
  rw [pow_one] at hc
  have hd := tr_pair (compl_pos W) (pos_pow h 2)
  rw [sub_mul, one_mul, tr_sub, sub_nonneg] at hd
  rw [sq, ← mul_assoc, ← mul_assoc, mul_assoc (proj W * Y) (proj W) (proj W),
    proj_sq, tr_cycle, ← mul_assoc, ← mul_assoc, proj_sq]
  exact hc.trans hd

theorem clip_average {X Y : ι → Op} {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, (X i).IsPositive)
    (hy : ∀ i, (Y i - X i).IsPositive) :
    tr ((average p X)^2) ≤ tr ((average p Y)^2) := by
  apply tr_square_mono (average_pos hp hx)
  have he : average p Y - average p X = average p (fun i => Y i - X i) := by
    simp only [average, smul_sub, Finset.sum_sub_distrib]
  rw [he]
  exact average_pos hp hy

theorem maps_subset {p e : ι → ℝ} {C : ι → S →ₗ[ℂ] E} {D ε δ : ℝ} {t : ℕ}
    (hp : ∀ i, 0 ≤ p i) (hnorm : ∑ i, p i = 1)
    (hD : 0 < D) (hn : 0 < (finrank ℂ S : ℝ))
    (hε : 0 ≤ ε) (hε' : 3 * ε ≤ 1) (he : ∑ i, p i * e i ≤ ε)
    (hl : ∀ i, LowerOnRestrictions (C i) (e i))
    (hu : D * tr ((average p fun i => C i ∘ₗ (C i).adjoint)^2) ≤
      (1+ε)*(finrank ℂ S : ℝ)^2)
    (ht : (1 - min 1 ((finrank ℂ S : ℝ) / D)) ^ t ≤ δ) :
    ∃ s : Finset ι, s.card ≤ t ∧
      (1 - 3*ε)*(1-δ)*D ≤ (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (C i)) : ℝ) := by
  choose X hx hy hdom hr hmass using fun i => clip_map (hl i)
  have hu' := (mul_le_mul_of_nonneg_left (clip_average hp hx hdom) hD.le).trans hu
  have hl' : (1-ε)*finrank ℂ S ≤ tr (average p X) := by
    rw [average, tr_sum]
    calc
      _ ≤ ((∑ i, p i) - ∑ i, p i * e i) * finrank ℂ S := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left he _) hn.le
      _ = ∑ i, p i * ((1-e i)*finrank ℂ S) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [tr_smul]
        exact mul_le_mul_of_nonneg_left (hmass i) (hp i)
  obtain ⟨s, hs, hcov⟩ :=
    quantitative_subset hp hnorm hx hy hD hn hε hε' hl' hu' ht
  refine ⟨s, hs, hcov.trans ?_⟩
  apply Nat.cast_le.mpr
  apply Submodule.finrank_mono
  exact iSup₂_mono fun i _ => hr i

end MathLab.Fill

