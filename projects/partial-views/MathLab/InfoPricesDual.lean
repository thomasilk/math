module

public import MathLab.InfoMinimax
public import MathLab.InfoScore

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Minimax

/-- A convex combination meets a target reward and all budgets if every price
system admits a pure choice covering the resulting net target. -/
theorem afford (r : A → ℝ) (g : I → A → ℝ) (z : ℝ) (b : I → ℝ)
    (h₀ : ∃ a, ∀ i, g i a ≤ b i)
    (h : ∀ c : I → ℝ, (∀ i, 0 ≤ c i) →
      ∃ a, z - ∑ i, c i * b i ≤ r a - ∑ i, c i * g i a) :
    ∃ p : Law A, z ≤ p.avg r ∧ ∀ i, p.avg (g i) ≤ b i := by
  obtain ⟨a₀, ha₀⟩ := h₀
  let _ : Nonempty A := ⟨a₀⟩
  let v : Option I → A → ℝ
    | none => fun a => z - r a
    | some i => fun a => g i a - b i
  have he (w : Option I → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ a, ∑ j, w j * v j a ≤ 0 := by
    rcases (hw none).eq_or_lt with hz | hz
    · refine ⟨a₀, ?_⟩
      rw [Fintype.sum_option, ← hz, zero_mul, zero_add]
      exact sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hw _) (sub_nonpos.mpr (ha₀ i))
    let c (i : I) := w (some i) / w none
    obtain ⟨a,ha⟩ := h c (fun i => div_nonneg (hw _) hz.le)
    refine ⟨a, ?_⟩
    rw [Fintype.sum_option]
    have h' := mul_le_mul_of_nonneg_left ha hz.le
    simp only [mul_sub, mul_sum, ← mul_assoc, c, mul_div_cancel₀ _ hz.ne'] at h'
    change w none * (z - r a) + ∑ i, w (some i) * (g i a - b i) ≤ 0
    rw [show (∑ i, w (some i) * (g i a - b i)) =
        ∑ i, w (some i) * g i a - ∑ i, w (some i) * b i from by
          simp only [mul_sub, sum_sub_distrib]]
    linarith only [h']
  obtain ⟨p,hp⟩ := mix_exists v he
  refine ⟨p, ?_, fun i => ?_⟩
  · have hz := hp none
    change p.avg (fun a => z - r a) ≤ 0 at hz
    rwa [Law.avg_sub, Law.avg_const, sub_nonpos] at hz
  · have hb := hp (some i)
    change p.avg (fun a => g i a - b i) ≤ 0 at hb
    rwa [Law.avg_sub, Law.avg_const, sub_nonpos] at hb

theorem price_upper (r : A → ℝ) (g : I → A → ℝ) (z : ℝ) (b : I → ℝ)
    (p : Law A) (hp : ∀ i, p.avg (g i) ≤ b i) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ a, r a - ∑ i, c i * g i a ≤ z) : p.avg r ≤ z + ∑ i, c i * b i := by
  have he := average_bound p _ z h
  have e : (∑ a, p a * (r a - ∑ i, c i * g i a)) = p.avg r - ∑ i, c i * p.avg (g i) := by
    simp only [Law.avg, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => mul_left_comm _ _ _
  rw [e, sub_le_iff_le_add] at he
  exact he.trans (add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hp i) (hc i)))

end Minimax

end MathLab.FiniteInfo

