module

public import MathLab.ProfileDetect

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

variable {K : IntermediateField ℚ ℂ} {M : Submodule ℚ ℂ}

/-- If u is old but exp u is new, no logarithm of exp u + 1 is in the
input span made from the old field and its logarithms. -/
theorem no_log_sum (hd : Discrepancy) (hK : Rigid M K)
    (hu : x ∈ K) (hv : exp x ∉ K) (he : exp y = exp x + 1) : y ∉ both K := by
  have hm : x ∉ M := fun h => hv (hK.outputs x h)
  obtain ⟨f,d,hf,hM,h⟩ := separator hd hm
  have die : ∀ u ∈ K, d u = 0 := hK.kill d fun u h' => by rw [h,hM u h',Rat.cast_zero]
  intro hy
  have g := derivative_inside die h hy
  have h₁ := h x
  rw [die x hu,zero_sub] at h₁
  have dx : d (exp x) = -(f x:ℂ)*exp x := (div_eq_iff (exp_ne_zero _)).mp
    (neg_eq_iff_eq_neg.mp h₁)
  have h₂ := h y
  rw [he,map_add,die _ (one_mem _),add_zero,dx] at h₂
  have good : exp x+1 ≠ 0 := he ▸ exp_ne_zero y
  apply translate_quotient hv (rationals _ (f x)) (by exact_mod_cast hf) good
  rw [show -(f x:ℂ)*exp x/(exp x+1) = d y - (f y:ℂ) by
    linear_combination -h₂]
  exact sub_mem g (rationals _ _)

/-- The largest possible one-step drop, from height 2j+4 to 2j+1. -/
theorem jump_three (hd : Discrepancy) (h : x ∈ rounds j) (hu : At (exp x) (2*j+1))
    (hn : y ≠ 0) (he : exp y = exp x + 1) : At y (2*(j+2)) := by
  have hp : At (exp y) (2*j+1) := he.symm ▸ hu.add_low (one_mem _)
  have hy : y ∈ rounds (j+2) := backwards (exp_edge hn) (upper j hp.odd)
  apply at_even hy
  intro hf
  have h1 := in_half hd (exp_edge hn) hf (lower (j+1) (upper j hp.odd))
  obtain ⟨M,hm⟩ := rounds_rigid j
  exact no_log_sum hd hm h hu.avoids he ((hm.expand.domain hd y).mpr ⟨h1,upper j hp.odd⟩)

end MathLab.ElPaths.Levels

