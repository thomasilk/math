module

public import MathLab.RecoverWidth

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

/-- An algebraic motion is a system of polynomial vectors closed under
multiplication and exact division by any nonzero scalar polynomial.
This also describes subspaces over the rational function field, via
intersection with polynomial vectors and clearing denominators. -/
structure Motion (K I : Type) [Field K] where
  vectors : Submodule K (Curve K I)
  cancel : ∀ (p : K[X]), p ≠ 0 → ∀ f : Curve K I,
    (fun i => p * f i) ∈ vectors ↔ f ∈ vectors

namespace Motion

variable (A : Motion K I)

def plane (y : K) : Space K I := A.vectors.map (atPoint y)

/-- Only the sections of the model that also satisfy the observed data. -/
def joint (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :=
  fits s W r d ⊓ A.vectors

def read (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) :=
  (A.joint s W r d).map (atPoint y)

def step (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) :=
  A.read s W r y d ⊔ A.read (s.erase y) W r y (d-1)

variable {s t : Finset K} {W : Reports K I} {r : I → ℤ} {y : K} {d e : ℤ} {f : Curve K I}

instance finite_joint (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    FiniteDimensional K (A.joint s W r d) :=
  Submodule.finiteDimensional_of_le (S₂ := fits s W r d) inf_le_left

omit [Fintype I] in
theorem shrink (hs : t ⊆ s) (hd : d ≤ e) :
    A.joint s W r d ≤ A.joint t W r e := by
  rintro g ⟨hg,hv⟩
  obtain ⟨hc,ha⟩ := mem_fits.mp hg
  exact ⟨mem_fits.mpr ⟨fun i => (hc i).mono (by omega),fun y hy => ha y (hs hy)⟩,hv⟩

omit [Fintype I] in
theorem affix : shift I y f ∈ A.vectors ↔ f ∈ A.vectors :=
  A.cancel _ (X_sub_C_ne_zero y) f

omit [Fintype I] in
theorem read_le : A.read s W r y d ≤ A.plane y :=
  Submodule.map_mono inf_le_right

omit [Fintype I] in
theorem read_sub : A.read s W r y d ≤ window s W r y d :=
  Submodule.map_mono inf_le_left

omit [Fintype I] in
theorem step_le :
    A.step s W r y d ≤ A.plane y ⊓ fiber s W r y d :=
  le_inf (sup_le A.read_le A.read_le) (sup_le_sup A.read_sub A.read_sub)

omit [Fintype I] in
theorem clash :
    A.read s W r y d ⊓ A.read (s.erase y) W r y (d-1) = A.read s W r y (d-1) := by
  apply le_antisymm
  · rintro _ ⟨⟨g,⟨hg,_⟩,rfl⟩,⟨f,⟨hf,hv⟩,he⟩⟩
    refine ⟨f,⟨mem_fits.mpr ⟨(mem_fits.mp hf).1,?_⟩,hv⟩,he⟩
    intro x hx
    by_cases e : x = y
    · subst x
      rw [he]
      exact (mem_fits.mp hg).2 _ hx
    · exact (mem_fits.mp hf).2 _ (mem_erase.mpr ⟨e,hx⟩)
  exact le_inf (Submodule.map_mono (A.shrink (Subset.refl _) (by omega)))
    (Submodule.map_mono (A.shrink (erase_subset _ _) le_rfl))

omit [Fintype I] in
theorem kernel :
    A.joint s W r d ⊓ LinearMap.ker (atPoint y) =
      (A.joint (s.erase y) W r (d-1)).map (shift I y) := by
  rw [joint, inf_right_comm, shift_kernel, joint]
  ext f
  refine ⟨?_,?_⟩
  · rintro ⟨⟨g,hg,rfl⟩,hv⟩
    exact ⟨g,⟨hg,A.affix.mp hv⟩,rfl⟩
  · rintro ⟨g,⟨hg,hv⟩,rfl⟩
    exact ⟨⟨g,hg,rfl⟩,A.affix.mpr hv⟩

theorem rank_loss (s : Finset K) (y : K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    finrank K (A.read s W r y d) + finrank K (A.joint (s.erase y) W r (d-1)) =
      finrank K (A.joint s W r d) := by
  have h := restriction_rank (A.joint s W r d) (atPoint y)
  rw [A.kernel, ← (Submodule.equivMapOfInjective (shift I y) (shift_inj I y) _).finrank_eq] at h
  exact h

theorem increase (s : Finset K) (y : K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    finrank K (A.step s W r y d) + finrank K (A.joint s W r (d-1)) =
      finrank K (A.joint s W r d) := by
  have ha := A.rank_loss s y W r d
  have hb := A.rank_loss s y W r (d-1)
  have hc := A.rank_loss (s.erase y) y W r (d-1)
  rw [erase_idem] at hc
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (A.read s W r y d) (A.read (s.erase y) W r y (d-1))
  rw [A.clash] at hd
  unfold step
  omega

end Motion

end MathLab.Recovery

