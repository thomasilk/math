import Questions
import MathLab.FrequencyLocate
import MathLab.FrequencyWitness
import MathLab.FrequencyConvex

namespace Proof
open MathLab.Frequencies Filter

private theorem eq_average : Questions.average = average := by
  funext m L F t
  induction L generalizing t with
  | nil => rfl
  | cons a L ih => simp only [Questions.average, average, ih]

private theorem eq_response : Questions.response = response := by
  funext m u L
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [Questions.response, response, ih]
    rfl

private theorem eq_recover {d : ℕ} (a : Fin d → ℝ) : Questions.Recover a = Recover a := by
  unfold Questions.Recover Recover
  rw [eq_average]
  rfl

private theorem eq_rate {d : ℕ} (a : Fin d → ℝ) (σ : ℝ) : Questions.Rate a σ = Rate a σ := by
  unfold Questions.Rate Rate
  rw [eq_response]
  rfl

theorem recovery : Questions.Recovery := by
  intro d _ hi
  rw [eq_recover]
  refine Good.recover (a := piSteps d) ?_ (piSteps_pos d)
  intro ε hε
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hi ε hε)
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro H hH q hq hqH p
  have hx : 1 ≤ max 1 L := le_max_left _ _
  have hx' : H ≤ max 1 L * H := le_mul_of_one_le_left (by linarith) hx
  have hm : L ≤ max 1 L * H :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (by linarith) hH)
  have ht := hL _ hm q hq (hqH.trans hx') p
  rw [show -(1 / (d : ℝ) + ε) = -(1 / (d : ℝ)) - ε by ring]
  exact ht

theorem equivalence : Questions.Equivalence := by
  intro d a hd ha
  rw [eq_recover]
  exact recover_iff hd ha

theorem rate : Questions.ExactRate := by
  intro d a σ hs hd
  rw [eq_rate]
  exact rate_iff (a := a) hs hd

theorem obstruction : Questions.Obstruction := by
  intro d a σ hd hr
  rw [eq_rate] at hr
  exact Rate.le_dimension (a := a) hr hd

theorem lattice : Questions.Lattice := by
  intro d a M hM
  exact grid_barrier a hM

theorem copies : Questions.Copies := by
  intro d a hd ha h ν δ w k c f F hδ hw hf hc he m t hm ht
  unfold Questions.read
  rw [eq_average]
  exact MathLab.Frequencies.copies hw k
    ((Good.recover h ha).limit hd hδ hf hc he hm ht)

private theorem eq_two (m r : ℕ) (b ν : ℝ) (F : ℝ → ℂ) :
    Questions.two_sided m r b ν F = two_sided m r b ν F := by
  unfold Questions.two_sided two_sided
  rw [eq_average]
  rfl

theorem count : Questions.Count := by
  intro m r c f F b ν w X I hm hc hp hf hX hπ h₁ h₂
  rw [eq_two]
  exact count_interval (b := b) (ν := ν) hm r hc hp hf I hX hπ h₁ h₂

theorem find : Questions.Find := by
  intro m r c f F b ν h D Y hm hc hp hf hY hπ hb ht he
  rw [eq_two] at he
  exact find_tone (b := b) (ν := ν) hm r hc hp hf hY hπ hb ht he

#print axioms count
#print axioms find
#print axioms recovery
#print axioms equivalence
#print axioms rate
#print axioms obstruction
#print axioms lattice
#print axioms copies

end Proof
