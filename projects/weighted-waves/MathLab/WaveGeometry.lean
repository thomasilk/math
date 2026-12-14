module

public import MathLab.WaveGram

/-! A set of points whose nonzero distances belong to a common
algebraically independent family after a single change of scale
is affinely independent. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Matrix
open scoped RealInnerProductSpace
variable {ι κ E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : κ → ℂ} {c : ℂ}

omit [Fintype ι] in
theorem twice_gram [DecidableEq ι] {u : ι → κ} {v : ι → ι → κ} {w : ι → E}
    (hu : ∀ i, x (u i) = c*‖w i‖)
    (hv : ∀ i j, i ≠ j → x (v i j) = c*‖w i-w j‖) (i j : ι) :
    labels x u v i j = (2*c^2)*(inner ℝ (w i) (w j) : ℂ) := by
  have he : (if i = j then 0 else x (v i j)^2) = (c*‖w i-w j‖)^2 := by
    split
    · next hi => simp [hi]
    · next hi => rw [hv i j hi]
  rw [labels,Matrix.of_apply,hu,hu,he,mul_pow c ‖w i-w j‖,← ofReal_pow,norm_sub_sq_real]
  push_cast
  ring

theorem independent_vectors [DecidableEq ι] (ha : AlgebraicIndependent ℚ x)
    {u : ι → κ} {v : ι → ι → κ} {w : ι → E}
    (hu : ∀ i, x (u i) = c*‖w i‖)
    (hv : ∀ i j, i ≠ j → x (v i j) = c*‖w i-w j‖) : LinearIndependent ℝ w := by
  rw [Fintype.linearIndependent_iff]
  intro a he
  have hz : labels x u v *ᵥ (fun j => (a j : ℂ)) = 0 := by
    funext i
    change (∑ j, labels x u v i j * (a j : ℂ)) = 0
    have hh := congrArg (fun z => inner ℝ (w i) z) he
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at hh
    calc
      _ = 2*c^2*((∑ j, a j * inner ℝ (w i) (w j) : ℝ) : ℂ) := by
        rw [ofReal_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [twice_gram hu hv,ofReal_mul]; ring
      _ = 0 := by rw [hh,ofReal_zero,mul_zero]
  have hh := eq_zero_of_mulVec_eq_zero (gram_ne ha u v) hz
  intro i
  exact ofReal_eq_zero.mp (congrFun hh i)

theorem independent_distances [FiniteDimensional ℝ E] (ha : AlgebraicIndependent ℚ x)
    {w : ι → E} (h : ∀ i j, i ≠ j → ∃ k, x k = c * ‖w i-w j‖) :
    Fintype.card ι ≤ Module.finrank ℝ E + 1 := by
  classical
  rcases isEmpty_or_nonempty ι with he|hn
  · simp
  let o : ι := Classical.choice hn
  let T := { i : ι // ¬i=o }
  let f : T → E := fun i => w i - w o
  have hu : ∀ i : T, ∃ k, x k = c*‖f i‖ := fun i => h i o i.2
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice hu
  have hv : ∀ p : T × T, ∃ k, p.1 ≠ p.2 → x k = c*‖f p.1-f p.2‖ := by
    rintro ⟨i,j⟩
    by_cases ht : i = j
    · exact ⟨u i, fun hi => (hi ht).elim⟩
    obtain ⟨k,hk⟩ := h i j fun he => ht (Subtype.ext he)
    exact ⟨k,fun _ => by simpa [f] using hk⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice hv
  have hl := independent_vectors ha (v := fun i j => v (i,j)) hu (fun i j => hv (i,j))
  have hc := hl.fintype_card_le_finrank
  have hc' : Fintype.card T = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl (fun i => i=o),Fintype.card_subtype_eq]
  omega

end MathLab.Waves

