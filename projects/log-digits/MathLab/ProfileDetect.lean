module

public import MathLab.ProfileAffine

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

variable {K : IntermediateField ℚ ℂ} {M : Submodule ℚ ℂ}
  {f : ℂ →ₗ[ℚ] ℚ} {d : Delta}

/-- Use a separator with rational values, so it takes values in *every*
coefficient field. This is crucial for a logarithm after a translation. -/
theorem separator (hd : Discrepancy) (hx : x ∉ M) :
    ∃ (f : ℂ →ₗ[ℚ] ℚ) (d : Delta), f x ≠ 0 ∧ (∀ u ∈ M, f u = 0) ∧
     ∀ u : ℂ, d u - d (exp u) / exp u = (f u:ℂ) := by
  obtain ⟨f,hf,hh⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨d,h⟩ := hd ((Algebra.linearMap ℚ ℂ).comp f).toAddMonoidHom
  exact ⟨f,d,hf,fun _ hu => LinearMap.mem_ker.mp (hh hu),h⟩

theorem derivative_inside (hK : ∀ u ∈ K, d u = 0)
    (h : ∀ u, d u - d (exp u) / exp u = (f u:ℂ))
    (hx : x ∈ both K) : d x ∈ K := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ha|ha
    · rw [hK _ ha]
      exact zero_mem _
    · have he := h a
      rw [hK _ ha,zero_div,sub_zero] at he
      rw [he]
      exact rationals _ _
  | zero => rw [map_zero];exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul q a _ ha =>
    rw [map_rat_smul,Rat.smul_def]
    exact mul_mem (rationals _ _) ha

/-- A nonconstant fractional linear transformation of a new element cannot
belong to the smaller field. We only need one special case. -/
theorem translate_quotient (he : x ∉ K) (hk : y ∈ K) (hn : y ≠ 0)
    (ht : x+1 ≠ 0) : -y*x/(x+1) ∉ K := by
  intro hu
  let c := -y*x/(x+1)
  have hc : c ∈ K := hu
  have h1 : c*(x+1) = -y*x := div_mul_cancel₀ _ ht
  have h2 : (c+y)*x = -c := by linear_combination h1
  have h3 : c+y ≠ 0 := by
    intro h0
    rw [h0,zero_mul,eq_comm,neg_eq_zero] at h2
    exact hn (by simpa [h2] using h0)
  apply he
  have hx := K.div_mem (K.neg_mem hc) (K.add_mem hc hk)
  rwa [← h2,mul_comm (c+y),mul_div_cancel_right₀ _ h3] at hx

end MathLab.ElPaths.Levels

