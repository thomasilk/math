import MathLab.FrameRestrict

/-!
Repeated independent draws from a finite family. The expected dimension
of the part missed after t steps is bounded by the trace of the t-th power
of the expected residual operator. No commutation of draws is assumed.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => E →ₗ[ℂ] E

variable {ι : Type*} [Fintype ι]

theorem real_pos_smul {X : Op} (hX : X.IsPositive) {r : ℝ} (hr : 0 ≤ r) :
    (r • X).IsPositive := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact hX.smul_of_nonneg (Complex.nonneg_iff.mpr ⟨hr, rfl⟩)

def average (p : ι → ℝ) (X : ι → Op) : Op := ∑ i, p i • X i

theorem average_pos {p : ι → ℝ} {X : ι → Op}
    (hp : ∀ i, 0 ≤ p i) (hX : ∀ i, (X i).IsPositive) : (average p X).IsPositive :=
  isPositive_sum _ fun i _ => real_pos_smul (hX i) (hp i)

theorem average_complement {p : ι → ℝ} (X : ι → Op) (h : ∑ i, p i = 1) :
    average p (fun i => 1 - X i) = 1 - average p X := by
  simp only [average, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h, one_smul]

variable [FiniteDimensional ℂ E]

theorem step_average (V : Submodule ℂ E) {p : ι → ℝ} {X : ι → Op}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hX : ∀ i, (1 - X i).IsPositive) (t : ℕ) :
    (∑ i, p i * tr (proj (V ⊓ LinearMap.ker (X i)) * (1 - average p X) ^ t)) ≤
      tr (proj V * (1 - average p X) ^ (t+1)) := by
  let B := 1 - average p X
  have he : average p (fun i => 1 - X i) = B := average_complement X hn
  have hb : B.IsPositive := he ▸ average_pos hp hX
  refine le_trans ?_ (compression hb (proj_adj V) (proj_sq V) t)
  calc
    _ ≤ ∑ i, p i * tr (proj V * (1 - X i) * proj V * B ^ t) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step_bound V (hX i) hb t) (hp i)
    _ = tr (proj V * (average p (fun i => 1 - X i)) * proj V * B ^ t) := by
      simp only [average, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        tr_sum, tr_smul]
    _ = _ := by rw [he]

/-- At each step we intersect the missed subspace with the kernel of an
independent measurement chosen with probabilities p. -/
def missed (p : ι → ℝ) (X : ι → Op) (V : Submodule ℂ E) : ℕ → ℝ
  | 0 => finrank ℂ V
  | t+1 => ∑ i, p i * missed p X (V ⊓ LinearMap.ker (X i)) t

theorem spectral_miss_from {p : ι → ℝ} {X : ι → Op}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hX : ∀ i, (1 - X i).IsPositive) (V : Submodule ℂ E) (t : ℕ) :
    missed p X V t ≤ tr (proj V * (1 - average p X) ^ t) := by
  induction t generalizing V with
  | zero => simp [missed, proj_trace]
  | succ t ih =>
    rw [missed]
    refine le_trans ?_ (step_average V hp hn hX t)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (hp i)

theorem spectral_miss {p : ι → ℝ} {X : ι → Op}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hX : ∀ i, (1 - X i).IsPositive) (t : ℕ) :
    missed p X ⊤ t ≤ tr ((1 - average p X) ^ t) := by
  simpa only [tr_proj_top] using spectral_miss_from hp hn hX ⊤ t

end MathLab.Fill
