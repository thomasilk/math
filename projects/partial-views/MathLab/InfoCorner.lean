module

public import MathLab.InfoOptimal

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Corner

/-- Three corners of the binary square. Each observer sees one coordinate. -/
def see (i : Bool) (a : Fin 3) : Bool :=
  if i then decide (a = 1) else decide (a = 2)

def prices : Bool → ℝ := fun _ => 1/2

def p : Law (Fin 3) where
  mass a := if a = 0 then 1/2 else 1/4
  nonneg a := by split <;> norm_num
  total := by norm_num [Fin.sum_univ_three]

theorem finite :
    ∀ s : Finset (Fin 3), 2^2 * s.card^2 ≤
      3^2 * (s.image (see true)).card * (s.image (see false)).card := by decide

theorem num (s : Finset (Fin 3)) :
    countScore see prices s = Real.log s.card - (1/2 * Real.log (s.image (see true)).card +
      1/2 * Real.log (s.image (see false)).card) := by
  have h (i : Bool) :
      Real.log (@Finset.image _ _ (fun x y => Classical.propDecidable (x = y)) (see i) s).card =
      Real.log (s.image (see i)).card := by
    exact congrArg (fun d : DecidableEq Bool => Real.log (@Finset.image _ _ d (see i) s).card)
      (Subsingleton.elim _ _)
  simp only [countScore, Fintype.sum_bool, prices, h]

theorem sets (s : Finset (Fin 3)) (hs : s.Nonempty) :
    countScore see prices s ≤ Real.log 3 - Real.log 2 := by
  have h1 := Law.cast_card_pos (hs.image (see true))
  have h2 := Law.cast_card_pos (hs.image (see false))
  have h3 := Law.cast_card_pos hs
  have he : (2:ℝ)^2 * (s.card:ℝ)^2 ≤
      3^2 * (s.image (see true)).card * (s.image (see false)).card := by exact_mod_cast finite s
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) h2.ne',
    Real.log_mul (by positivity) h1.ne', Real.log_pow, Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [num]
  linarith only [h]

theorem value : score see prices p = 3/4 * Real.log 3 - 1/2 * Real.log 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have h14 : Real.log (1/4) = -(2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), h4, Real.log_one, zero_sub]
  have h12 : Real.log (1/2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have h34 : Real.log (3/4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), h4]
  simp only [score, Law.H_eq, Fintype.sum_bool, Fin.sum_univ_three, Law.map_apply, prices, p, see]
  norm_num
  linarith only [h14,h12,h34]

/-- A single probability law beats every set score. -/
theorem gap (s : Finset (Fin 3)) (hs : s.Nonempty) :
    countScore see prices s < score see prices p := by
  have h4 := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) < 2^2)
  rw [Real.log_pow] at h4
  norm_num only [Nat.cast_ofNat] at h4
  rw [value]
  linarith only [sets s hs,h4]

theorem impossible {op : Fin 3 → Fin 3 → Fin 3} {v : Bool → Bool → Bool → Bool} :
    ¬ Compatible see op v := by
  intro h
  obtain ⟨a, ha, _, hp, _⟩ := h.optimal (c := prices) (by intro; norm_num [prices])
  exact (gap a ha.ne).not_ge (hp p)

end Corner

end MathLab.FiniteInfo

