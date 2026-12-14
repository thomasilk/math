module

public import MathLab.WaveStability

/-! Add the same cushion to the squared distances, then round each edge
up independently by a smaller amount. No regularity of the starting shape is assumed. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Matrix

variable {ι E F : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {D : ι → ι → ℝ} {a h : ℝ}

def model (o : ι) (w : ι → F) (a : ℝ) : Matrix {i // i ≠ o} {i // i ≠ o} ℝ :=
  gram ℝ (fun i : {i // i ≠ o} => w i - w o) +
    (a • gram ℝ (fun _ : {i // i ≠ o} => (1:ℝ)))

theorem model_pos (o : ι) (w : ι → F) (ha : 0 ≤ a) : (model o w a).PosSemidef := by
  classical
  exact (posSemidef_gram ℝ (fun i : {i // i ≠ o} => w i - w o)).add
    ((posSemidef_gram ℝ (fun _ : {i // i ≠ o} => (1:ℝ))).smul ha)

omit [Fintype ι] in
theorem model_entry (o : ι) (w : ι → F) (a : ℝ) (i j : {i // i ≠ o}) :
    model o w a i j = (‖w i-w o‖^2 + ‖w j-w o‖^2 - ‖w i-w j‖^2)/2 + a := by
  rw [model,Matrix.add_apply,Matrix.smul_apply,gram_apply,gram_apply,Real.inner_apply,smul_eq_mul]
  have he := norm_sub_sq_real (w i - w o) (w j - w o)
  rw [sub_sub_sub_cancel_right] at he
  linarith

theorem rounded_psd (o : ι) (w : ι → F)
    (hh : 0 ≤ h) (ha : Fintype.card ι*h ≤ a) (hz : ∀ i, D i i = 0)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, i ≠ j →
      ‖w i-w j‖^2 + 2*a ≤ D i j ^ 2 ∧ D i j ^ 2 ≤ ‖w i-w j‖^2 + 2*a + h) :
    (edgeGram o D).PosSemidef := by
  classical
  have hp := model_pos o w (le_trans (by positivity) ha)
  have heh : (edgeGram o D).IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    simp only [star_trivial,edgeGram,of_apply]
    rw [hs j i]
    ring
  have hm : (edgeGram o D - model o w a).PosSemidef := by
    have hc : Fintype.card {i // i ≠ o} ≤ Fintype.card ι := Fintype.card_subtype_le _
    have hc' : (Fintype.card {i // i ≠ o}:ℝ) ≤ Fintype.card ι := by exact_mod_cast hc
    apply compensate hh ((mul_le_mul_of_nonneg_right hc' hh).trans ha) (heh.sub hp.1)
    intro i j
    simp only [Matrix.sub_apply,model_entry,edgeGram,of_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
    have hi := he i o i.2
    have hj := he j o j.2
    by_cases h' : i = j
    · subst j
      simp only [hz,sub_self,norm_zero,ite_true]
      rw [abs_le]
      constructor <;> linarith
    · have hq := he i j (fun e => h' (Subtype.ext e))
      rw [ite_eq_right h',abs_le]
      constructor <;> linarith
  simpa only [sub_add_cancel] using hm.add hp

theorem rounded (hd : Fintype.card ι ≤ Module.finrank ℝ E + 1) (w : ι → F)
    (hh : 0 ≤ h) (ha : Fintype.card ι*h ≤ a) (hn : ∀ i j, 0 ≤ D i j)
    (hz : ∀ i, D i i = 0) (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, i ≠ j →
      ‖w i-w j‖^2 + 2*a ≤ D i j ^ 2 ∧ D i j ^ 2 ≤ ‖w i-w j‖^2 + 2*a + h) :
    ∃ z : ι → E, ∀ i j, ‖z i-z j‖ = D i j := by
  rcases isEmpty_or_nonempty ι with hem|hne
  · exact ⟨fun _ => 0,fun i => isEmptyElim i⟩
  let o := Classical.choice hne
  exact realize_edges hd o hn hz hs (rounded_psd o w hh ha hz hs he)

end MathLab.Waves

