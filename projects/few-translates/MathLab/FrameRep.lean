import MathLab.FrameCoordinates
import MathLab.FrameIndex

/-! A group acting by left translation on labels moves one star to
every other. This gives a unitary permutation representation. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
variable {G : Type} [Group G] [Fintype G] {k a d : ℕ}

omit [Fintype G] in
theorem left_apply (g h : G) : Equiv.mulLeft g h = g*h := rfl

def shift (g : G) (u : Choices G k) : Choices G k :=
  ⟨u.val.map (Equiv.mulLeft g).toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_map, size_choice]⟩⟩

theorem shift_one (u : Choices G k) : shift 1 u = u := by
  apply Subtype.ext
  ext i
  simp only [shift, mem_map, Equiv.coe_toEmbedding, left_apply, one_mul]
  simp

theorem shift_mul (g h : G) (u : Choices G k) : shift (g*h) u = shift g (shift h u) := by
  apply Subtype.ext
  ext i
  simp only [shift, map_map, mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    left_apply, mul_assoc]

def perm (g : G) : Equiv.Perm (Index G k a d) :=
  let e : Equiv.Perm (Choices G k) :=
    ⟨shift g, shift g⁻¹, fun i => by rw [← shift_mul, inv_mul_cancel, shift_one],
      fun i => by rw [← shift_mul, mul_inv_cancel, shift_one]⟩
  Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl _)

theorem perm_one (i : Index G k a d) : perm 1 i = i := by
  rcases i with ⟨u,j⟩|j
  · change Sum.inl (shift 1 u,j) = _
    rw [shift_one]
  · rfl

theorem perm_mul (g h : G) (i : Index G k a d) :
    perm (g*h) i = perm g (perm h i) := by
  rcases i with ⟨u,j⟩|j
  · change Sum.inl (shift (g*h) u,j) = Sum.inl (shift g (shift h u), j)
    rw [shift_mul]
  · rfl

theorem perm_star (g : G) (i : Index G k a d) :
    perm g i ∈ hit {g} ↔ i ∈ hit {1} := by
  rcases i with ⟨u,j⟩|j
  · change (Sum.inl (shift g u, j) : Index G k a d) ∈ hit {g} ↔ _
    rw [in_star, in_star]
    simp [shift]
  · exact iff_of_false (right_miss j _) (right_miss j _)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (V : OrthonormalBasis (Index G k a d) ℂ E)

def mover (g : G) : Module.End ℂ E :=
  (V.equiv V (perm g)).toLinearEquiv.toLinearMap

theorem mover_basis (g : G) (i : Index G k a d) : mover V g (V i) = V (perm g i) :=
  V.equiv_apply_basis V (perm g) i

def rep : G →* Module.End ℂ E where
  toFun := mover V
  map_one' := by
    apply V.toBasis.ext
    intro i
    change mover V 1 (V i) = V i
    rw [mover_basis, perm_one]
  map_mul' g h := by
    apply V.toBasis.ext
    intro i
    change mover V (g*h) (V i) = mover V g (mover V h (V i))
    rw [mover_basis, mover_basis, mover_basis, perm_mul]

theorem unitary (g : G) (x y : E) :
    ⟪rep V g x, rep V g y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (V.equiv V (perm g)).inner_map_map x y

theorem push_mask (g : G) : rep V g * mask V (hit {1}) = mask V (hit {g}) * rep V g := by
  apply V.toBasis.ext
  intro i
  change mover V g (mask V (hit {1}) (V i)) = mask V (hit {g}) (mover V g (V i))
  rw [mask_apply, mover_basis, mask_apply]
  by_cases h : i ∈ hit {1}
  · rw [ite_eq_left h, ite_eq_left ((perm_star g i).mpr h), mover_basis]
  · rw [ite_eq_right h, ite_eq_right (mt (perm_star g i).mp h), map_zero]

end MathLab.Fill.Stars

