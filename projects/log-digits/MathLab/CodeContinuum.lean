module

public import MathLab.CodeBranches

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {s t : ℝ} {a b : ℕ → ℕ}

def put {α : Type} (x : α) (u : ℕ → α) (n : ℕ) : α := Nat.casesOn n x u

theorem put_inj {α : Type} (x : α) : Injective (put x) := by
  intro u v h
  exact funext fun n => congrFun h (n+1)

theorem Names.before (h : Names b t) (k : ℕ) : Names (put k b) (letter k t) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨C,hC⟩ := hx.bound
  refine ⟨put (letter k (x 0)) x,⟨⟨max C (letter k (x 0)),?_⟩,?_⟩,rfl⟩
  · rintro (_|n)
    · exact le_max_right _ _
    · exact (hC n).trans (le_max_left _ _)
  · rintro (_|n)
    · rfl
    · exact hx.read n

def Many (t : ℝ) : Prop :=
  ∃ G : (ℕ → Bool) → (ℕ → ℕ), Injective G ∧ ∀ u, Names (G u) t

theorem Many.before (h : Many t) (k : ℕ) : Many (letter k t) := by
  obtain ⟨G,hi,hG⟩ := h
  exact ⟨put k ∘ G,(put_inj k).comp hi,fun u => (hG u).before k⟩

theorem gap (ht : seed < t) : 2*(t-seed) ≤ (Real.exp t - 2) - seed := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-seed))
    (Real.exp_pos seed).le
  rw [← Real.exp_add,add_sub_cancel,seed_spec.2] at hh
  nlinarith [seed_spec.1]

theorem many_step (n : ℕ) (ht : seed < t) (hu : 1/2 ≤ 2^n * (t-seed)) : Many t := by
  induction n generalizing t with
  | zero =>
    have hh : seed+1/2 ≤ t := by rw [pow_zero] at hu; linarith
    exact ⟨spell t,spell_injective hh,spell_names hh⟩
  | succ n ih =>
    have hh : seed < Real.exp t - 2 := by linarith [gap ht]
    have hm : 1/2 ≤ 2^n * (Real.exp t - 2 - seed) := by
      rw [pow_succ,mul_assoc] at hu
      exact hu.trans (mul_le_mul_of_nonneg_left (gap ht) (by positivity))
    have h := (ih hh hm).before 0
    rw [letter,max_eq_left (seed_spec.1.trans hh).le,Nat.cast_zero,zero_add,
      sub_add_cancel,Real.log_exp] at h
    exact h

/-- All real numbers strictly larger than the seed admit at least continuum
many different bounded expansions. No transcendence hypothesis is used. -/
theorem continuum (ht : seed < t) : Many t := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/2)/(t-seed)) (show (1:ℝ) < 2 by norm_num)
  exact many_step n ht ((div_lt_iff₀ (sub_pos.mpr ht)).mp hn).le

/-- At most one of the expansions of any number can be eventually periodic. -/
theorem periodic_unique (hd : Discrepancy) (ha : Names a t) (hb : Names b t)
    (hra : Repeats a) (hrb : Repeats b) : a = b := by
  let u : Word := ⟨a,suffix_finite.mpr hra⟩
  let v : Word := ⟨b,suffix_finite.mpr hrb⟩
  have h : X u = X v := ((names_word u).unique ha).trans (hb.unique (names_word v))
  have e : u = v := (independent hd).injective (congrArg Complex.ofReal h)
  exact congrArg Subtype.val e

end MathLab.LogCode

