module

public import MathLab.CodeDigits

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {ι : Type} {p : ι → ι}

/-- Complete criterion for arbitrary transition graphs having finite orbits. -/
theorem digit_independent (hd : Discrepancy) (hp : FiniteOrbits p) (a : ι → ℕ) :
    AlgebraicIndependent Liouvillian (number hp a) ↔ Injective (digits p a) := by
  refine ⟨fun h _ _ he => h.injective ((digit_test hd hp).mpr he),fun hi => ?_⟩
  apply independent_differences hd (number_E hp a) (number_outside hd hp a)
  intro i j hij hm
  exact hij (hi ((digit_test hd hp).mp (equal_of_small hd hp hm)))

def suffix (b : ℕ → ℕ) (n k : ℕ) : ℕ := b (k+n)

/-- Initial segments and eventual periods can be arbitrarily long. -/
def Repeats (b : ℕ → ℕ) : Prop := ∃ N h : ℕ, 0 < h ∧ ∀ n ≥ N, b (n+h) = b n

theorem suffix_finite {b : ℕ → ℕ} : (Set.range (suffix b)).Finite ↔ Repeats b := by
  constructor
  · intro hf
    let _ := hf.to_subtype
    obtain ⟨k,l,hn,h⟩ := Finite.exists_ne_map_eq_of_infinite
      (Set.rangeFactorization (suffix b))
    have step {u v : ℕ} (h : suffix b u = suffix b v) (hv : u < v) : Repeats b := by
      refine ⟨u,v-u,by omega,fun n hnu => ?_⟩
      have hh := congrFun h (n-u)
      rw [suffix,suffix,Nat.sub_add_cancel hnu,show n-u+v = n+(v-u) by omega] at hh
      exact hh.symm
    have e : suffix b k = suffix b l := congrArg Subtype.val h
    rcases hn.lt_or_gt with h|h
    · exact step e h
    · exact step e.symm h
  · rintro ⟨N,h,hh,hs⟩
    refine ((Set.finite_Iio (N+h)).image (suffix b)).subset ?_
    rintro _ ⟨n,rfl⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N+h
      · exact ⟨n,hn,rfl⟩
      · have he : suffix b n = suffix b (n-h) := by
          funext k
          unfold suffix
          rw [← hs (k+(n-h)) (by omega),show k+(n-h)+h = k+n by omega]
        rw [he]
        exact ih (n-h) (by omega)

/-- A word is an actual sequence. Changing the presentation of a period
does not give a new word. -/
abbrev Word := {b : ℕ → ℕ // (Set.range (suffix b)).Finite}

def letterAt (b : Word) : ℕ := b.val 0

def shift (b : Word) : Word := by
  refine ⟨suffix b.val 1,b.property.subset ?_⟩
  rintro _ ⟨n,rfl⟩
  exact ⟨n+1,by funext k; simp only [suffix,Nat.add_assoc]⟩

theorem nth_shift (b : Word) (n : ℕ) : (shift^[n] b).val = suffix b.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    change suffix (shift^[n] b).val 1 = _
    rw [ih]
    funext k
    unfold suffix
    exact congrArg b.val (by omega : k+1+n = k+(n+1))

theorem shift_finite : FiniteOrbits shift := by
  intro b
  refine (b.property.preimage (Set.injOn_of_injective Subtype.val_injective)).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨n,(nth_shift b n).symm⟩

theorem digit_shift (b : Word) : digits shift letterAt b = b.val := by
  funext n
  simp only [digits,letterAt,nth_shift,suffix,zero_add]

def X := value shift_finite letterAt

theorem independent (hd : Discrepancy) : AlgebraicIndependent Liouvillian
    (fun b : Word => (X b : ℂ)) := by
  apply (digit_independent hd shift_finite letterAt).mpr
  intro b c h
  rw [digit_shift,digit_shift] at h
  exact Subtype.ext h

end MathLab.LogCode

