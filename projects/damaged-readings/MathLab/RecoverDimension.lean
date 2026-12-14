module

public import MathLab.RecoverPair

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ} {y : K}

omit [Fintype I] in
/-- Splitting the independent coordinate bounds. -/
def unpack (K : Type) [Field K] (r : I → ℤ) (d : ℤ) :
    allowance K r d ≃ₗ[K] (∀ i, degreeLT K (d+r i+1).toNat) where
  toFun f i := ⟨f.val i, Submodule.mem_pi.mp f.property i (Set.mem_univ _)⟩
  invFun f := ⟨fun i => (f i).val, Submodule.mem_pi.mpr fun i _ => (f i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance finite_bound (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  Module.Finite.of_surjective (degreeLTEquiv K n).symm.toLinearMap
    (degreeLTEquiv K n).symm.surjective

instance finite_allowance (F : Type) [Field F] (r : I → ℤ) (d : ℤ) :
    FiniteDimensional F (allowance F r d) :=
  Module.Finite.of_surjective (unpack F r d).symm.toLinearMap (unpack F r d).symm.surjective

instance finite_fits (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    FiniteDimensional K (fits s W r d) :=
  Submodule.finiteDimensional_of_le (S₂ := allowance K r d) inf_le_left

theorem bound_rank (K : Type) [Field K] (r : I → ℤ) (d : ℤ) :
    finrank K (allowance K r d) = ∑ i, (d+r i+1).toNat := by
  rw [(unpack K r d).finrank_eq,finrank_pi_fintype]
  refine sum_congr rfl fun i _ => ?_
  rw [(degreeLTEquiv K _).finrank_eq,finrank_pi,Fintype.card_fin]

variable {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

theorem restriction_rank (P : Submodule K A) [FiniteDimensional K P] (f : A →ₗ[K] B) :
    finrank K (P.map f) + finrank K (P ⊓ LinearMap.ker f : Submodule K A) = finrank K P := by
  have h := (f.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,
    (Submodule.equivSubtypeMap P (LinearMap.ker (f.domRestrict P))).finrank_eq,
    LinearMap.ker_domRestrict, Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

theorem cost (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    (∑ i, (d+r i+1).toNat) + (∑ a ∈ s, finrank K (W a)) ≤
      finrank K (fits s W r d) + s.card * Fintype.card I := by
  have hc := restriction_rank (allowance K r d) (claims s W)
  rw [bound_rank] at hc
  have hb := Submodule.finrank_le (Submodule.map (claims s W) (allowance K r d))
  rw [finrank_pi_fintype] at hb
  have he :
      (∑ a : s, finrank K ((I → K) ⧸ W a)) + (∑ a ∈ s, finrank K (W a)) =
        s.card * Fintype.card I := by
    rw [← attach_eq_univ, ← sum_attach s (fun a => finrank K (W a)),← sum_add_distrib]
    simp [Submodule.finrank_quotient_add_finrank]
  unfold fits
  omega

end MathLab.Recovery

