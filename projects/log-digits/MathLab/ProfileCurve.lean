module

public import MathLab.ProfileRounds

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

variable {b d p : ℕ}

theorem turn_curve (hj : j ≤ i) (hi : i ≤ j+2)
    (e : ∀ n, n ≤ p → a n = 2*(i+(p-n)))
    (f : ∀ n, a (p+1+n) = 2*(j+n)+1) : whole a = curve (i+p) (i+j) := by
  funext n
  unfold whole curve
  rcases le_or_gt n p with h|h
  · rw [e n h]
    omega
  · have he := f (n-(p+1))
    rw [show p+1+(n-(p+1))=n by omega] at he
    omega

theorem Shape.formula (h : Shape a) : ∃ d b, b ≤ 2*d ∧ whole a = curve d b := by
  rcases h with ⟨j,h⟩|⟨p,i,j,hj,hi,e,f⟩
  · refine ⟨j+1,2*(j+1),le_rfl,?_⟩
    funext n
    unfold whole curve
    rw [h]
    omega
  · exact ⟨i+p,i+j,by omega,turn_curve hj hi e f⟩

/-- A half-step profile with exactly the desired whole-round costs. -/
def resolve (p i j : ℕ) (n : ℕ) :=
  if n ≤ p then 2*(i+(p-n)) else 2*(j+(n-(p+1)))+1

theorem attain (hb : b ≤ 2*d) : ∃ a, Shape a ∧ whole a = curve d b := by
  let i := (b+1)/2
  let j := b/2
  let p := d-i
  let a := resolve p i j
  have hj : j ≤ i := by omega
  have hi : i ≤ j+2 := by omega
  have e : ∀ n, n ≤ p → a n = 2*(i+(p-n)) := fun _ hn => ite_eq_left hn
  have f : ∀ n, a (p+1+n) = 2*(j+n)+1 := by
    intro n
    unfold a resolve
    rw [ite_eq_right (by omega)]
    omega
  refine ⟨a,.inr ⟨p,i,j,hj,hi,e,f⟩,?_⟩
  rw [turn_curve hj hi e f,show i+p=d by omega,show i+j=b by omega]

theorem unique_curve (h : Shape a) :
    whole a (whole a 0) ≤ 2 * whole a 0 ∧
    whole a = curve (whole a 0) (whole a (whole a 0)) := by
  obtain ⟨d,b,hb,e⟩ := h.formula
  rw [e,curve_start hb,curve_read]
  exact ⟨hb,rfl⟩

end MathLab.ElPaths.Levels

