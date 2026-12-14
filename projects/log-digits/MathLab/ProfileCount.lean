module

public import MathLab.ProfileAll

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

abbrev Fixed (d : ℕ) := {a : ℕ → ℕ // CanOccur a ∧ a 0 = d}
abbrev UpTo (D : ℕ) := {a : ℕ → ℕ // CanOccur a ∧ a 0 ≤ D}

def row (hd : Discrepancy) (d : ℕ) (b : Fin (2*d+1)) : Fixed d :=
  ⟨curve d b.val,(everywhere hd (Nat.lt_succ_iff.mp b.isLt)).possible,
    curve_start (Nat.lt_succ_iff.mp b.isLt)⟩

theorem row_bij (hd : Discrepancy) (d : ℕ) : Bijective (row hd d) := by
  constructor
  · intro u v he
    exact Fin.ext (same_curve (Nat.lt_succ_iff.mp u.isLt) (Nat.lt_succ_iff.mp v.isLt)
      (congrArg Subtype.val he)).2
  · rintro ⟨f,hf,h0⟩
    obtain ⟨hb,he⟩ := hf.formula hd
    rw [h0] at he hb
    exact ⟨⟨f d,Nat.lt_succ_iff.mpr hb⟩,Subtype.ext he.symm⟩

theorem fixed_count (hd : Discrepancy) (d : ℕ) : Nat.card (Fixed d) = 2*d+1 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (row_bij hd d)),Nat.card_fin]

/-- Walk around the outer two edges of an integer square. The distance
from the origin in the maximum norm gives the initial cost. -/
def square (hd : Discrepancy) (D : ℕ) (v : Fin (D+1) × Fin (D+1)) : UpTo D :=
  let i := v.1.val
  let j := v.2.val
  let d := max i j
  let b := d+j-i
  have hb : b ≤ 2*d := by omega
  ⟨curve d b,(everywhere hd hb).possible,(curve_start hb).trans_le (by omega)⟩

theorem square_bij (hd : Discrepancy) (D : ℕ) : Bijective (square hd D) := by
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ ⟨⟨k,hk⟩,⟨l,hl⟩⟩ he
    have eq := congrArg Subtype.val he
    change curve (max i j) (max i j+j-i) = curve (max k l) (max k l+l-k) at eq
    have h := same_curve (by omega) (by omega) eq
    exact Prod.ext (Fin.ext (show i = k by omega)) (Fin.ext (show j = l by omega))
  · rintro ⟨f,hf,hD⟩
    obtain ⟨hb,he⟩ := hf.formula hd
    let d := f 0
    let b := f d
    change b ≤ 2*d at hb
    let i := min d (2*d-b)
    let j := min d b
    refine ⟨(⟨i,by omega⟩,⟨j,by omega⟩),Subtype.ext ?_⟩
    change curve (max i j) (max i j+j-i) = f
    rw [show max i j = d by omega,show d+j-i = b by omega]
    exact he.symm

theorem square_count (hd : Discrepancy) (D : ℕ) : Nat.card (UpTo D) = (D+1)^2 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (square_bij hd D)),
    Nat.card_prod,Nat.card_fin,pow_two]

end MathLab.ElPaths.Levels

