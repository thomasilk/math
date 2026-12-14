module

public import MathLab.CodeHistory
public import MathLab.CodePaths
public import MathLab.CodeScale

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Complex Function
variable {b c : ℕ → ℕ} {x : ℕ → ℝ} {t : ℂ}

/-- The key for the value at position n+2 consists of the first n digits. -/
def key (b : ℕ → ℕ) : ∀ n : ℕ, History n
  | 0 => ()
  | n+1 => (key b n,b n)

def address (b : ℕ → ℕ) (n : ℕ) : Σ k, History k := ⟨n,key b n⟩

theorem same_key (n : ℕ) : key b n = key c n ↔ ∀ i < n, b i = c i := by
  induction n with
  | zero => exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ => rfl⟩
  | succ n ih =>
    change (key b n,b n) = (key c n,c n) ↔ _
    rw [Prod.mk.injEq,ih]
    constructor
    · rintro ⟨h,hh⟩ i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hlt
      · exact hh
      · exact h i hlt
    · exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩

theorem same_address (n m : ℕ) :
    address b n = address c m ↔ n = m ∧ ∀ i < n, b i = c i := by
  constructor
  · intro h
    have e : n = m := congrArg Sigma.fst h
    subst m
    exact ⟨rfl,(same_key n).mp (by simpa only [address,Sigma.mk.injEq,heq_eq_eq,true_and] using h)⟩
  · rintro ⟨rfl,h⟩
    exact congrArg (Sigma.mk n) ((same_key n).mpr h)

theorem Fits.out (h : Fits b x) (n : ℕ) :
    Complex.exp (x n) = (x (n+1) : ℂ) + (b n+2 : ℂ) := by
  rw [← ofReal_exp,h.exp,ofReal_add,ofReal_add,ofReal_natCast,ofReal_ofNat]

theorem Fits.next_formula (h : Fits b x) (n : ℕ) :
    Complex.exp (x (n+1)) = factor (b n) * Complex.exp (Complex.exp (x n)) := by
  rw [factor,← exp_add,h.out n]
  congr 1
  abel

theorem Fits.normal (h : Fits b x) (h0 : (x 0 : ℂ) = t) (n : ℕ) :
    Complex.exp (Complex.exp (x n)) = core t n (key b n) := by
  induction n with
  | zero => rw [h0]; rfl
  | succ n ih =>
    rw [h.next_formula,ih]
    rfl

theorem Fits.recover (h : Fits b x) (h0 : (x 0 : ℂ) = t) (n : ℕ) :
    (x (n+2) : ℂ) = factor (b n) * core t n (key b n) + (-(b (n+1)+2 : ℂ)) := by
  rw [← h.normal h0 n,← h.next_formula,h.out,add_neg_cancel_right]

end MathLab.LogCode

