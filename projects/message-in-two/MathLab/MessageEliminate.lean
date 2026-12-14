module

public import MathLab.MessageBounds

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- An infinite sequence with finite prefix w and constant suffix r. -/
def pad (r : ℕ) : List ℕ → ℕ → ℕ
  | [] => fun _ => r
  | a :: w => put a (pad r w)

theorem pad_lt {r : ℕ} (hr : r < m) (w : List ℕ) (hw : ∀ a ∈ w, a < m) :
    ∀ n, pad r w n < m := by
  induction w with
  | nil => exact fun _ => hr
  | cons a w ih =>
    rintro (_|n)
    · exact hw a (by simp)
    · exact ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) n

def far (l h u v : ℕ) : Bool := decide (h < u ∨ v < l)

/-- Every branch leaves the permitted interval, either along the way or at
the end. All arithmetic in the test is on natural numbers. -/
def ruledOut (m B A C E F : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], l, h => far l h E F
  | a :: w, l, h => far l h A C ||
    (decide (h < K) && (List.range (B+1)).all fun d =>
      decide (d%m ≠ a) ||
        ruledOut m B A C E F w (expLo l-P*(d+2)) (expHi h-P*(d+2)))

variable {B A C E F l h r : ℕ}

theorem cannot_eliminate (w : List ℕ) (hx : Fits b x) (hd : ∀ n, b n ≤ B)
    (hc : Carries m (pad r w) b)
    (hi : Box l h (x 0)) (hm : ∀ n, Box A C (x n))
    (he : Box E F (x w.length)) : ruledOut m B A C E F w l h ≠ true := by
  induction w generalizing x b l h with
  | nil =>
    intro bad
    exact hi.compatible he (of_decide_eq_true bad)
  | cons a w ih =>
    intro bad
    rw [ruledOut,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at bad
    rcases bad with bad|⟨hk,hw⟩
    · exact hi.compatible (hm 0) (of_decide_eq_true bad)
    have ho := hw (b 0) (List.mem_range.mpr (Nat.lt_succ_iff.mpr (hd 0)))
    rw [Bool.or_eq_true] at ho
    rcases ho with ho|ho
    · exact of_decide_eq_true ho (hc 0)
    apply ih (dropped hx) (fun n => hd (n+1)) (fun n => hc (n+1))
      (shift hx hi (of_decide_eq_true hk)) (fun n => hm (n+1)) he ho


end MathLab.LogCode.Residue

