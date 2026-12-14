import MathLab.Turn
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Applying several averages multiplies their responses. Including a step
of length one controls the original frequency as well as its multiples.
-/
noncomputable section
namespace MathLab.Frequencies
open Real

def response (m : ℕ) (u : ℝ) : List ℝ → ℂ
  | [] => 1
  | a :: as => pulse m (u * a) * response m u as

def steps {d : ℕ} (a : Fin d → ℝ) : List ℝ := 1 :: List.ofFn a

def repeated (r : ℕ) (L : List ℝ) : List ℝ := (List.replicate r L).flatten

theorem response_append (m : ℕ) (u : ℝ) (L K : List ℝ) :
    response m u (L ++ K) = response m u L * response m u K := by
  induction L with
  | nil => simp [response]
  | cons a L ih => simp only [List.cons_append, response, ih, mul_assoc]

theorem response_repeated (m r : ℕ) (u : ℝ) (L : List ℝ) :
    response m u (repeated r L) = response m u L ^ r := by
  induction r with
  | zero => simp [repeated, response]
  | succ r ih =>
    rw [show repeated (r+1) L = L ++ repeated r L by simp [repeated, List.replicate_succ],
        response_append, ih, pow_succ']

theorem repeated_nonneg {L : List ℝ} (h : ∀ a ∈ L, 0 ≤ a) (r : ℕ) :
    ∀ a ∈ repeated r L, 0 ≤ a := by
  intro a ha
  obtain ⟨K, hK, hak⟩ := List.mem_flatten.mp ha
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hK
  exact h a hak

theorem steps_nonneg {d : ℕ} {a : Fin d → ℝ} (h : ∀ i, 0 ≤ a i) :
    ∀ b ∈ steps a, 0 ≤ b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact zero_le_one
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact h i

variable {m : ℕ}

theorem response_le (hm : 0 < m) (u : ℝ) (L : List ℝ) : ‖response m u L‖ ≤ 1 := by
  induction L with
  | nil => simp [response]
  | cons a L ih =>
    rw [response, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pulse_le hm _)).trans ih

theorem response_le_pulse (hm : 0 < m) (u : ℝ) {a : ℝ} {L : List ℝ} (ha : a ∈ L) :
    ‖response m u L‖ ≤ ‖pulse m (u * a)‖ := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [response, norm_mul]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact mul_le_of_le_one_right (norm_nonneg _) (response_le hm _ _)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (pulse_le hm _)).trans (ih ha)

theorem response_dist (hm : 0 < m) (u : ℝ) {a : ℝ} {L : List ℝ} (ha : a ∈ L) :
    2 * (m : ℝ) * ‖response m u L‖ * |u * a - round (u * a)| ≤ 1 := by
  refine le_trans ?_ (pulse_dist hm (u * a))
  gcongr
  exact response_le_pulse hm u ha

end MathLab.Frequencies
