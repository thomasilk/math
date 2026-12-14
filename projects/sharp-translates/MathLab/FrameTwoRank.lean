import MathLab.FrameTwoMoment

/-! Dimension of the span, the source, the portion not allowed and the target. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
namespace Two

variable {G : Type} [Group G] [Fintype G] {k l x y d : ℕ}
local notation "I" => Points G k l x y d
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (V : OrthonormalBasis (Points G k l x y d) ℂ E)

theorem projected : mask V target ∘ₗ inputMap V = inputMap V := by
  rw [← coords_proj]
  exact partial_post _ (coords_mono V (sub_target _))

theorem sweep (g : G) :
    (usable V).map (mask V target ∘ₗ rho V g ∘ₗ inputMap V) ≤ coords V (visible {g}) := by
  have he : mask V target ∘ₗ rho V g ∘ₗ inputMap V = rho V g ∘ₗ inputMap V := by
    change (mask V target * rho V g) ∘ₗ inputMap V = _
    rw [(commutes V g).eq]
    change rho V g ∘ₗ (mask V target ∘ₗ inputMap V) = _
    rw [projected]
  have hi := view_subspace V allowed source (selected 1)
  have hi' : (usable V).map (inputMap V) ≤ coords V (visible {1}) := by
    refine hi.trans (coords_mono V ?_)
    rw [← visible_eq]
    exact fun _ h => mem_inter.mpr ((@mem_inter I (Classical.typeDecidableEq I) _ _ _).mp h)
  rw [he, Submodule.map_comp]
  apply (Submodule.map_mono hi').trans
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨rho V g a,(DFunLike.congr_fun (move_mask V g (move_visible g)) a).symm⟩

theorem span_size (L : Finset G) :
    finrank ℂ ↥(⨆ i ∈ L, (usable V).map (mask V target ∘ₗ rho V i ∘ₗ inputMap V)) +
      (Fintype.card G - L.card).choose k * x ≤ (Fintype.card G).choose k * x := by
  have hs : (⨆ i ∈ L, (usable V).map (mask V target ∘ₗ rho V i ∘ₗ inputMap V)) ≤
      coords V (visible L) := by
    apply iSup₂_le
    intro g hg
    exact (sweep V g).trans (coords_mono V (disjSum_mono (star_subset hg) (by rfl)))
  have hh := Submodule.finrank_mono hs
  rw [coords_rank,visible,card_disjSum,card_empty,add_zero] at hh
  exact (Nat.add_le_add_right hh _).trans_eq (size_hit L)

omit [Group G] in
theorem target_rank : finrank ℂ ↥(LinearMap.range (mask V target)) =
    (Fintype.card G).choose k * x + (Fintype.card G).choose l * y :=
  (coords_rank V target).trans size_target

theorem source_rank : finrank ℂ (T V) = (selected 1 : Finset I).card + d :=
  (coords_rank V source).trans size_source

theorem usable_rank : finrank ℂ ↥(usable V) = (hit {1} : Finset (Index G k x 0)).card + d :=
  (Submodule.comapSubtypeEquivOfLe (coords_mono V sub_allowed)).finrank_eq.trans
    ((coords_rank V _).trans size_allowed)

theorem near {a : ℝ} (ha : a * (finrank ℂ (T V) : ℝ) ≤ (selected 1 : Finset I).card) :
    LowerOnRestrictions (mask V target ∘ₗ inputMap V) (1-a) := by
  rw [projected]
  apply partial_near (coords_mono V sub_source)
  rw [coords_rank V (selected 1)]
  exact ha

end Two

end MathLab.Fill.Stars
