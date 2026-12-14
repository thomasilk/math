import MathLab.DelayPulse

/-! Only the two settings zero and one are needed. All other strengths follow from linearity, even when they vary at each step. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T F : H →L[ℂ] H} {M : Submodule ℂ H}

def binary (T F : H →L[ℂ] H) (M : Submodule ℂ H) : ℕ → H → Prop
  | 0, y => y ∈ M
  | n+1, y => binary T F M n (T y) ∧ binary T F M n ((T+F) y)

theorem block_combination (T F : H →L[ℂ] H) (a : ℕ → ℂ) (u v : H) (b c : ℂ) (n : ℕ) :
    block T F a (b • u + c • v) n =
      b • block T F a u n + c • block T F a v n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [block, ih, map_add, map_smul]
    module

theorem first_amplitude {n : ℕ} {y : H}
    (h : ∀ a : ℕ → ℂ, block T F a y (n+1) ∈ M)
    (b : ℂ) (a : ℕ → ℂ) : block T F a (T y + b • F y) n ∈ M := by
  let c : ℕ → ℂ := fun i => if i = 0 then b else a (i-1)
  have he : (fun i => c (1+i)) = a := by
    funext i
    simp [c, Nat.add_comm]
  have hu := h c
  rw [Nat.add_comm, block_add, he, block, block, show c 0 = b from rfl] at hu
  exact hu

theorem binary_iff (T F : H →L[ℂ] H) (M : Submodule ℂ H) (n : ℕ) (y : H) :
    binary T F M n y ↔ ∀ a : ℕ → ℂ, block T F a y n ∈ M := by
  induction n generalizing y with
  | zero => simp [binary, block]
  | succ n ih =>
    rw [binary, ih, ih]
    constructor
    · rintro ⟨hl,hr⟩ a
      rw [Nat.add_comm n 1, block_add, block, block]
      have he : T y + a 0 • F y = (1-a 0) • T y + a 0 • (T+F) y := by
        rw [add_apply]
        module
      rw [he, block_combination]
      exact M.add_mem (M.smul_mem _ (hl _)) (M.smul_mem _ (hr _))
    · intro h
      constructor
      · intro a
        simpa only [zero_smul,add_zero] using first_amplitude h 0 a
      · intro a
        simpa only [one_smul, add_apply] using first_amplitude h 1 a

theorem binary_preserves (T F : H →L[ℂ] H) (M : Submodule ℂ H) (r : ℕ) :
    (∀ y ∈ M, binary T F M r y) ↔ preserves T F r M := by
  simp only [binary_iff]
  exact ⟨fun h a y hy => h y hy a, fun h y hy a => h a y hy⟩

end MathLab.Delay
