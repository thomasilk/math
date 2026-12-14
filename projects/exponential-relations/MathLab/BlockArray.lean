module

public import MathLab.BlockRows
public import MathLab.BlockLaw

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Series

variable {ι : Type} (n : ι → ℕ) (r : ι → ℝ) (hr : ∀ i, r i ≤ 1)
  (j : ∀ i, Fin (n i+2))

def table (u : Σ i, Fin (n i+2)) : ℂ :=
  if u.2 = j u.1 then (root (hr u.1) (n u.1) : ℂ)
  else exp ((root (hr u.1) (n u.1) : ℂ) ^ (u.2.val+1))

theorem array (hd : Discrepancy) (ha : ∀ i, (r i : ℂ) ∈ Numbers) :
    AlgebraicIndependent Outer.L (table n r hr j) ↔ Function.Injective (fun i => (n i,r i)) := by
  let p (i : ι) := (row (hr i) (ha i) (n i)).data
  have he (i : ι) : (p i).x = (root (hr i) (n i) : ℂ) := congrArg Complex.ofReal (row_eq ..)
  have hf (i : ι) (k : Fin (n i+2)) : (p i).e k = k.val+1 := rfl
  have hv : table n r hr j = power_values p j := by
    funext u
    unfold table power_values
    rw [he,hf]
    by_cases hu : u.2 = j u.1 <;> simp [hu]
  rw [hv,power_test _ _ hd]
  constructor
  · intro h i k e
    apply h
    simp only [he]
    have h1 : n i = n k := congrArg Prod.fst e
    have h2 : r i = r k := congrArg Prod.snd e
    rw [h1]
    congr 2
  · intro h i k e
    simp only [he] at e
    obtain ⟨hn,hr'⟩ := identify (hr i) hd (hr k) (ha i) (ha k) (Complex.ofReal_injective e)
    exact h (Prod.ext hn hr')

end Series

end MathLab.Blocks

