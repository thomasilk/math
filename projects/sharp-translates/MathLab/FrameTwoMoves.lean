import MathLab.FrameTwoBlocks

/-! One translation moves both families. The target stays fixed. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
namespace Two

variable {G : Type} [Group G] [Fintype G] {k l x y d : ℕ}
local notation "I" => Points G k l x y d

def move (g : G) : Equiv.Perm I := Equiv.sumCongr (perm g) (perm g)

theorem one_move (i : I) : move 1 i = i := by
  rcases i with i|i <;> simp [move,perm_one]

theorem mul_move (g h : G) (i : I) : move (g*h) i = move g (move h i) := by
  rcases i with i|i <;> simp [move,perm_mul]

theorem perm_live (g : G) (i : Index G k x d) : perm g i ∈ live ↔ i ∈ live := by
  rcases i with ⟨u,j⟩|j
  · exact iff_of_true (left_live (G := G) (d := d) (shift g u,j)) (left_live _)
  · exact iff_of_false (right_dead _) (right_dead _)

theorem move_target (g : G) (i : I) : move g i ∈ target ↔ i ∈ target := by
  rcases i with i|i <;> simp [move,target,perm_live]

theorem move_visible (g : G) (i : I) : move g i ∈ visible {g} ↔ i ∈ visible {1} := by
  rcases i with i|i <;> simp [move,visible,perm_star]

theorem move_selected (g : G) (i : I) : move g i ∈ selected g ↔ i ∈ selected 1 := by
  rcases i with i|i <;> simp [move,selected,perm_star]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (V : OrthonormalBasis (Points G k l x y d) ℂ E)

omit [FiniteDimensional ℂ E] in
def action (g : G) : Module.End ℂ E := (V.equiv V (move g)).toLinearEquiv.toLinearMap

omit [FiniteDimensional ℂ E] in
theorem action_on (g : G) (i : I) : action V g (V i) = V (move g i) :=
  V.equiv_apply_basis V (move g) i

omit [FiniteDimensional ℂ E] in
def rho : G →* Module.End ℂ E where
  toFun := action V
  map_one' := by
    apply V.toBasis.ext
    intro i
    change action V 1 (V i) = V i
    rw [action_on, one_move]
  map_mul' g h := by
    apply V.toBasis.ext
    intro i
    change action V (g*h) (V i) = action V g (action V h (V i))
    rw [action_on, action_on, action_on, mul_move]

omit [FiniteDimensional ℂ E] in
theorem isometry (g : G) (x y : E) :
    ⟪rho V g x, rho V g y⟫_ℂ = ⟪x,y⟫_ℂ := (V.equiv V (move g)).inner_map_map x y

omit [FiniteDimensional ℂ E] in
theorem move_mask (g : G) {s t : Finset I} (h : ∀ i, move g i ∈ t ↔ i ∈ s) :
    rho V g * mask V s = mask V t * rho V g := by
  apply V.toBasis.ext
  intro i
  change action V g (mask V s (V i)) = mask V t (action V g (V i))
  rw [mask_apply, action_on, mask_apply]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, ite_eq_left ((h i).mpr hi), action_on]
  · rw [ite_eq_right hi, ite_eq_right (mt (h i).mp hi), map_zero]

omit [FiniteDimensional ℂ E] in
theorem commutes (g : G) : Commute (mask V target) (rho V g) :=
  (move_mask V g (move_target g)).symm

end Two

end MathLab.Fill.Stars
