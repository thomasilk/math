module

public import MathLab.CodeFactors

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Complex ElPaths
variable {t : ℂ}

/-- A finite word in chronological order. -/
def History : ℕ → Type
  | 0 => Unit
  | n+1 => History n × ℕ

/-- One normal form representative per prefix. -/
def core (t : ℂ) : ∀ n : ℕ, History n → ℂ
  | 0 => fun _ => exp (exp t)
  | n+1 => fun w => exp (factor w.2 * core t n w.1)

theorem core_mem (ht : t ∈ Numbers) (n : ℕ) :
    ∀ w, core t n w ∈ H (n+2) := by
  induction n with
  | zero =>
    intro _
    exact exp_stage (N := (H 1).toSubmodule) (exp_stage (N := Numbers.toSubmodule) ht)
  | succ n ih =>
    intro w
    exact exp_stage (N := (H (n+2)).toSubmodule) ((H (n+2)).mul_mem
      (height_mono Numbers (by omega : 1 ≤ n+2) (factor_mem w.2)) (ih w.1))

theorem core_layer (hd : Discrepancy) (ht : t ∈ Numbers) (hn : t ≠ 0) (n : ℕ) :
    AlgebraicIndependent (H (n+1)) (core t n) := by
  induction n with
  | zero => exact root_free hd ht hn
  | succ n ih =>
    have hw (k : ℕ) : factor k ∈ H (n+1) :=
      height_mono Numbers (by omega : 1 ≤ n+1) (factor_mem k)
    have hi := weighted ih hw (factors hd)
    exact (numbers_rigid.next (n+1)).exponentials hd
      (fun i => (H (n+2)).mul_mem (height_mono Numbers (by omega : n+1 ≤ n+2) (hw i.2))
        (core_mem ht n i.1)) hi

theorem shifted_stack {B : ℕ → IntermediateField ℚ ℂ} {I : ℕ → Type}
    {w : ∀ n : ℕ, I n → ℂ} (h : Monotone B) (hw : ∀ n i, w n i ∈ B (n+2))
    (hi : ∀ n, AlgebraicIndependent (B (n+1)) (w n)) :
    AlgebraicIndependent (B 1) (fun u : Σ n, I n => w u.1 u.2) := by
  have hh : Monotone (fun n => B (n+1)) := fun _ _ he => h (Nat.succ_le_succ he)
  exact stack_all hh (w := fun u : Σ n, I n => w u.1 u.2) hw hi

/-- One algebraically independent family for the entire tree. -/
theorem core_all (hd : Discrepancy) (ht : t ∈ Numbers) (hn : t ≠ 0) :
    AlgebraicIndependent (H 1) (fun w : Σ n, History n => core t w.1 w.2) := by
  exact shifted_stack (B := H) (w := core t) (I := History) (height_mono Numbers)
    (core_mem ht) (core_layer hd ht hn)

end MathLab.LogCode

