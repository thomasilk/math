import MathLab.FrameInstance

/-! Converting the elementary parameter tests into a genuine action. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
namespace Two

variable {a c m p w : ℝ} {M k l x y d t : ℕ}

variable {G : Type} [Group G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (V : OrthonormalBasis (Points G k l x y d) ℂ E)

omit [Group G] in
theorem target_value : (finrank ℂ ↥(LinearMap.range (mask V target)) : ℝ) =
    width (Fintype.card G) k x + width (Fintype.card G) l y := by
  rw [target_rank, Nat.cast_add]
  rfl

theorem selected_value :
    ((selected 1 : Finset (Points G k l x y d)).card : ℝ) =
      fraction (Fintype.card G) k * width (Fintype.card G) k x +
      fraction (Fintype.card G) l * width (Fintype.card G) l y := by
  rw [selected,card_disjSum,Nat.cast_add,hit_ratio,hit_ratio]

include V in
theorem realize_on [IsCyclic G] (H : Fits a c m p t w (Fintype.card G) k l x y d) :
    hard a c m p t w := by
  let D := width (Fintype.card G) k x + width (Fintype.card G) l y
  have hn : (finrank ℂ (T V) : ℝ) = p*D := by
    rw [source_rank,Nat.cast_add,selected_value]
    exact H.total
  refine ⟨G,T V,E,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    rho V,mask V target,inputMap V,usable V,isometry V,mask_symm V _,commutes V,?_,?_,?_,
    ?_,near V ?_,?_,?_⟩
  · rw [target_value]
    exact H.dimension
  · rw [hn]
    exact mul_pos H.aspect H.dimension
  · rw [target_value]
    exact hn
  · rw [usable_rank,Nat.cast_add,hit_ratio,hn]
    unfold D
    linarith only [H.total,H.kept]
  · rw [hn,selected_value]
    exact H.full
  · rw [target_value,hn,← inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card G : ℝ)),
      mul_left_comm,moment]
    exact H.moment
  · intro L ht
    have hh := span_size V L
    have h₁ := Nat.mul_le_mul_right x (Nat.choose_le_choose k
      (Nat.sub_le_sub_left ht (Fintype.card G)))
    have hh' := (Nat.add_le_add_left h₁ _).trans hh
    rw [target_value]
    refine lt_of_le_of_lt ?_ H.small
    rw [le_sub_iff_add_le,width,width,← Nat.cast_add]
    exact Nat.cast_le.mpr hh'

theorem Fits.realize (H : Fits a c m p t w M k l x y d) : hard a c m p t w := by
  let : NeZero M := ⟨H.positive.ne'⟩
  let C := Multiplicative (ZMod M)
  have hc : Fintype.card C = M := by rw [Fintype.card_multiplicative,ZMod.card]
  apply realize_on (EuclideanSpace.basisFun (Points C k l x y d) ℂ)
  rwa [hc]

end Two

end MathLab.Fill.Stars
