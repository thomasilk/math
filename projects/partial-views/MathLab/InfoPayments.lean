module

public import MathLab.InfoPivot

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs
variable {m n p u v w a g r h q : ℕ} {b c : Fin m → ℕ}

/-- Capacity of three kinds of slot. The most valuable pays a, then
we take whichever of r and h is larger. -/
def reward (a g q r h v : ℕ) :=
  let z := v - q*g
  a * min v (q*g) + if h ≤ r then r * min z q + h * min (z-q) g
    else h * min z g + r * min (z-g) q

theorem greedy {a b c x y z X Y Z : ℕ}
    (hab : b ≤ a) (hbc : c ≤ b)
    (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) (hs : x+y+z ≤ v) :
    a*x+b*y+c*z ≤ a*min v X + (b*min (v-X) Y + c*min (v-X-Y) Z) := by
  have hx' : x ≤ min v X := by omega
  have hy' : x+y ≤ min v X + min (v-X) Y := by omega
  have hz' : x+y+z ≤ min v X + min (v-X) Y + min (v-X-Y) Z := by omega
  have h₁ : b*x + a*min v X ≥ a*x + b*min v X := by
    have aug (r s : ℕ) (hh : r ≤ s) : b*r+a*s ≥ a*r+b*s := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
      nlinarith only [Nat.mul_le_mul_right d hab]
    exact aug _ _ hx'
  have h₂ : c*(x+y)+b*(min v X+min (v-X) Y) ≥
      b*(x+y)+c*(min v X+min (v-X) Y) := by
    have aug (r s : ℕ) (hh : r ≤ s) : c*r+b*s ≥ b*r+c*s := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
      nlinarith only [Nat.mul_le_mul_right d hbc]
    exact aug _ _ hy'
  linarith only [h₁,h₂,Nat.mul_le_mul_left c hz']

theorem reward_upper {s l t : ℕ} (hr : r ≤ a) (hh : h ≤ a)
    (hs : s ≤ q*g) (hl : l ≤ q) (ht : t ≤ g) (hv : s + l + t ≤ v) :
    a*s + r*l + h*t ≤ reward a g q r h v := by
  unfold reward
  dsimp only
  split
  · rename_i h₁
    exact greedy hr h₁ hs hl ht hv
  · rename_i h₁
    rw [add_right_comm]
    exact greedy hh (by omega) hs ht hl (by omega)

theorem reward_parts (hv : q*g ≤ v) (a r h : ℕ) :
    ∃ l t : ℕ, l ≤ q ∧ t ≤ g ∧ q*g + l + t ≤ v ∧
      reward a g q r h v = a*(q*g) + r*l + h*t := by
  unfold reward
  dsimp only
  rw [min_eq_right hv]
  split
  · refine ⟨min (v-q*g) q, min (v-q*g-q) g,by omega,by omega,by omega,?_⟩
    rw [add_assoc]
  · refine ⟨min (v-q*g-g) q,min (v-q*g) g,by omega,by omega,by omega,?_⟩
    rw [add_assoc,add_comm (h * _)]

theorem reward_low (hv : v ≤ q*g) (a r h : ℕ) :
    reward a g q r h v = a*v := by
  simp [reward,min_eq_left hv,Nat.sub_eq_zero_of_le hv]

/-- A quotient q and possibly one partial rectangle of width h.
The sum of all widths can be truncated at m*a. -/
def rows (m a u : ℕ) := min m (u/a)
def extra (m a u : ℕ) := min u (m*a) - rows m a u*a

theorem rows_le (m a u : ℕ) : rows m a u ≤ m := min_le_left _ _

theorem extra_facts (ha : 0 < a) (m u : ℕ) :
    rows m a u*a + extra m a u = min u (m*a) ∧ extra m a u < a ∧
    (rows m a u = m → extra m a u = 0) := by
  have ht : rows m a u*a ≤ m*a := Nat.mul_le_mul_right a (rows_le ..)
  have hs : rows m a u*a ≤ u :=
    (Nat.mul_le_mul_right a (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  unfold extra
  refine ⟨by omega,?_,fun h => by rw [h]; omega⟩
  rcases le_total m (u/a) with h|h
  · rw [rows,min_eq_left h]
    omega
  · have hh := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (u/a))
    rw [rows,min_eq_right h]
    rw [Nat.succ_mul] at hh
    omega

def candidate (m u v w a : ℕ) :=
  reward a (depth a w) (rows m a u) (w - a * depth a w) (extra m a u) v

end Pairs

end MathLab.FiniteInfo

