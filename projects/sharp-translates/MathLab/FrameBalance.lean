import MathLab.FrameDual

/-!
Two separate traces are available, even though only one of them
corresponds to directions we may actually select.
-/
noncomputable section
namespace MathLab.Fill
open LinearMap Module
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Op" => E →ₗ[ℂ] E

/-- a is the full trace guarantee per input dimension, c is the restricted
guarantee, m is a ceiling on the full second moment, and r is a proposed
usable fraction of the output space. -/
structure AdmissibleRate (a c m r : ℝ) : Prop where
  positive : 0 < c
  le : c ≤ a
  fraction : 0 < r
  proper : r < 1
  slope : r*a < c
  bound : r*(1-r)*(m-a^2) ≤ (c-r*a)^2

variable {a c m r : ℝ}

theorem AdmissibleRate.split (H : AdmissibleRate a c m r) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ α ≤ c ∧ a = α+β ∧ r*(m - β^2) ≤ α*(2*c-α) := by
  let β := (a-c)/(1-r)
  let α := a - β
  have hp := sub_pos.mpr H.proper
  have hb : 0 ≤ β := div_nonneg (sub_nonneg.mpr H.le) hp.le
  have hβ : β*(1-r) = a-c := div_mul_cancel₀ _ hp.ne'
  have he : a = α + β := by unfold α; ring
  have hc : c = α + r*β := by unfold α; linarith only [hβ]
  have hα : (1-r)*α = c-r*a := by rw [he,hc]; ring
  have ha := pos_of_mul_pos_right (hα.symm ▸ sub_pos.mpr H.slope : 0 < (1-r)*α) hp.le
  have hle : α ≤ c := by rw [hc]; exact le_add_of_nonneg_right (mul_nonneg H.fraction.le hb)
  refine ⟨α,β,ha,hb,hle,he,?_⟩
  apply le_of_mul_le_mul_left _ hp
  have h := H.bound
  rw [← hα, he] at h
  rw [hc]
  linarith only [h]

/-- Lower bound on the effective rank, in homogeneous form. -/
theorem effective {A Y : Op} {n : ℝ} (W : Submodule ℂ E) (H : AdmissibleRate a c m r)
    (hD : 0 < (finrank ℂ W : ℝ)) (hn : 0 < n)
    (hA : A.IsPositive) (hY : Y.IsPositive) (hdom : (Y-A).IsPositive)
    (hs : proj W * Y = Y) (hl : c*n ≤ tr A) (hv : a*n ≤ tr Y)
    (hu : (finrank ℂ W : ℝ)*tr (Y^2) ≤ m*n^2) :
    r*(finrank ℂ W : ℝ)*tr (A^2) ≤ (tr A)^2 := by
  obtain ⟨α,β,ha,hb,hac,he,hm⟩ := H.split
  rw [he] at hv
  exact dual_estimate hD hn H.fraction ha hb hac (tr_nonneg (pos_pow hA 2))
    hl hv hu hm (fun _ _ => two_direction hA hY hdom W hs)

end MathLab.Fill
