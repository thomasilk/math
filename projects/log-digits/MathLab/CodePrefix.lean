module

public import MathLab.CodePeriodic

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function

def blanks : Word := ⟨fun _ => 0,suffix_finite.mpr ⟨0,1,one_pos,fun _ _ => rfl⟩⟩

def prepend (k : ℕ) (b : Word) : Word := by
  refine ⟨fun n => Nat.casesOn n k b.val,suffix_finite.mpr ?_⟩
  obtain ⟨N,h,hh,he⟩ := suffix_finite.mp b.property
  refine ⟨N+1,h,hh,?_⟩
  rintro (_|n) hn
  · omega
  · rw [Nat.succ_add]
    exact he n (by omega)

theorem pos (b : Word) : 0 < X b := value_pos _ _ _

theorem read (b : Word) : Real.exp (X b) = X (shift b) + (letterAt b + 2 : ℝ) :=
  value_exp _ _ _

theorem blank_value : X blanks = seed := by
  apply seed_exists.unique ⟨pos blanks,?_⟩ seed_spec
  rw [read,show shift blanks = blanks from rfl,show letterAt blanks = 0 from rfl]
  simp

theorem prefixed (k : ℕ) (b : Word) : X (prepend k b) = letter k (X b) :=
  fixed_value shift_finite letterAt (prepend k b)

/-- A least reading exists, even though digit values are unbounded. -/
theorem least (b : Word) : seed ≤ X b := by
  obtain ⟨z,⟨c,⟨n,rfl⟩,rfl⟩,hm⟩ := ((shift_finite b).image X).exists_minimal
    ((Set.range_nonempty _).image X)
  have he (k : ℕ) : X (shift^[n] b) ≤ X (shift^[k] b) :=
    le_of_not_gt (fun h => h.not_ge (hm ⟨_,Set.mem_range_self k,rfl⟩ h.le))
  refine le_trans ?_ (he 0)
  by_contra! h
  have ha := exp_sub_lt (pos _) h
  have hb := he (n+1)
  rw [iterate_succ_apply'] at hb
  rw [read,seed_spec.2] at ha
  linarith [Nat.cast_nonneg (α := ℝ) (letterAt (shift^[n] b))]

def EventuallyZero (b : Word) : Prop := ∃ n : ℕ, shift^[n] b = blanks

theorem add_prefix (k : ℕ) {b : Word} (h : EventuallyZero b) :
    EventuallyZero (prepend k b) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n+1,?_⟩
  rw [iterate_succ_apply]
  exact hn

theorem outside (hd : Discrepancy) (b : Word) : (X b : ℂ) ∉ Liouvillian :=
  number_outside hd shift_finite letterAt b

end MathLab.LogCode

