module

public import MathLab.CodeTree

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Complex Function
variable {ι J : Type} {t : ℂ}

theorem scaled_test {K : IntermediateField ℚ ℂ} {z : J → ℂ}
    (hi : AlgebraicIndependent K z) (f : ι → J) (u v : ι → K) (hu : ∀ i, u i ≠ 0) :
    AlgebraicIndependent K (fun i => (u i : ℂ)*z (f i) + (v i : ℂ)) ↔ Injective f := by
  refine (affine_iff (z := z ∘ f) u v hu).trans ?_
  exact ⟨fun h _ _ e => h.injective (congrArg z e),fun h => hi.comp f h⟩

/-- All finite and infinite collections of tails at positions ≥ 2 across
all the different expansions of the *same* nonzero algebraic number.
Only the position and the prefix ending two positions earlier matter. -/
theorem prefix_test (hd : Discrepancy) (ht : t ∈ Numbers) (hn : t ≠ 0)
    {b : ι → ℕ → ℕ} {x : ι → ℕ → ℝ} (h : ∀ i, Fits (b i) (x i))
    (h0 : ∀ i, (x i 0 : ℂ) = t) (n : ι → ℕ) :
    AlgebraicIndependent (H 1) (fun i => (x i (n i+2) : ℂ)) ↔
      Injective (fun i => address (b i) (n i)) := by
  let u (i : ι) : H 1 := ⟨factor (b i (n i)),factor_mem _⟩
  let v (i : ι) : H 1 := ⟨-(b i (n i+1)+2 : ℂ),
    (H 1).neg_mem ((H 1).add_mem (natCast_mem _ _) (ofNat_mem _ _))⟩
  have hu (i : ι) : u i ≠ 0 := fun h' => exp_ne_zero (-(b i (n i)+2 : ℂ))
    (congrArg Subtype.val h')
  have he : (fun i => (x i (n i+2) : ℂ)) =
      (fun i => (u i : ℂ) * core t (n i) (key (b i) (n i)) + (v i : ℂ)) :=
    funext fun i => (h i).recover (h0 i) _
  rw [he]
  exact scaled_test (core_all hd ht hn) (fun i => address (b i) (n i)) u v hu

end MathLab.LogCode

