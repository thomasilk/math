module

public import MathLab.DepthInterval
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section
namespace MathLab.ElPaths
open Module Complex ExpCycle ClosedTuples



variable {z : ℕ → ℂ} {I : Set ℕ} {a : ℕ}

/-- A set of positions on one path. Intermediate positions may be left out. -/
structure Path (z : ℕ → ℂ) (I : Set ℕ) : Prop where
  elementary : ∀ i ∈ I, z i ∈ Liouvillian
  join : ∀ i ∈ I, ∀ j ∈ I, Walk z i j

/-- Which positions enter for the first time at this step? -/
abbrev Fresh (z : ℕ → ℂ) (I : Set ℕ) (n : ℕ) :=
  {i : ℕ // i ∈ I ∧ z i ∈ stair (n+1) ∧ z i ∉ stair n}

theorem first_appearance (h : z a ∈ Liouvillian) (ha : z a ∉ stair 0) :
    ∃ n, z a ∈ stair (n+1) ∧ z a ∉ stair n := by
  classical
  have ht : ∃ n, z a ∈ stair n := by
    obtain ⟨k,hk⟩ := some_round.mp h
    exact ⟨2*k,by rwa [even_stair]⟩
  have he := Nat.find_spec ht
  have hu (k : ℕ) (h : k < Nat.find ht) := Nat.find_min ht h
  cases hh : Nat.find ht with
  | zero => rw [hh] at he; exact False.elim (ha he)
  | succ n =>
    rw [hh] at he hu
    exact ⟨n,he,hu n (Nat.lt_succ_self n)⟩

variable (hd : Discrepancy)
include hd

theorem Path.only (p : Path z I) (n : ℕ) : Subsingleton (Fresh z I n) := by
  have hh (i j : Fresh z I n) (h : i.val < j.val) : False := by
    have e := p.join i i.property.1 j j.property.1
    exact (e.separate hd h i.property.2.1 j.property.2.1).elim i.property.2.2 j.property.2.2
  exact ⟨fun i j => Subtype.ext (le_antisymm (le_of_not_gt (hh j i)) (le_of_not_gt (hh i j)))⟩

theorem Path.at_most_one (p : Path z I) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (h : z i ∈ Numbers) (h' : z j ∈ Numbers) : i = j := by
  rcases lt_trichotomy i j with hu|hu|hu
  · exact False.elim ((p.join i hi j hj).one_algebraic hd hu h h')
  · exact hu
  · exact False.elim ((p.join j hj i hi).one_algebraic hd hu h' h)

theorem Path.one_step (p : Path z I) (n : ℕ) :
    AlgebraicIndependent (stair n) (fun i : Fresh z I n => z i) := by
  let _ := p.only hd n
  cases isEmpty_or_nonempty (Fresh z I n) with
  | inl h => exact algebraicIndependent_empty_type
  | inr h =>
    obtain ⟨i⟩ := h
    apply (algebraicIndependent_singleton_iff i).mpr
    exact fun hx => i.property.2.2 (stair_full n _ hx)

/-- All points outside any prescribed step are jointly independent over
that entire field, including for infinite paths. -/
theorem Path.above (p : Path z I) (a : ℕ) :
    AlgebraicIndependent (stair a) (fun i : {i : ℕ // i ∈ I ∧ z i ∉ stair a} => z i) := by
  let J := fun n => Fresh z I (a+n)
  let f : (Σ n, J n) → ℕ := fun i => i.2.val
  apply cover_independent f {i | i ∈ I ∧ z i ∉ stair a} _ (z := z)
  · have hh : Monotone (fun n => stair (a+n)) :=
      fun _ _ h => stair_mono (Nat.add_le_add_left h a)
    apply stack_all (w := z ∘ f) hh
    · intro n i
      rw [← Nat.add_assoc]
      exact i.property.2.1
    · exact fun n => p.one_step hd (a+n)
  · rintro i ⟨hi,hh⟩
    obtain ⟨n,hn,hu⟩ := first_appearance (p.elementary i hi)
      (fun h => hh (stair_mono (Nat.zero_le a) h))
    have ha : a ≤ n := le_of_not_gt fun h => hh (stair_mono (Nat.succ_le_of_lt h) hn)
    refine ⟨⟨n-a,⟨i,hi,?_,?_⟩⟩,rfl⟩ <;> rwa [Nat.add_sub_of_le ha]

theorem Path.independent (p : Path z I) :
    AlgebraicIndependent Numbers (fun i : {i : ℕ // i ∈ I ∧ z i ∉ Numbers} => z i) :=
  p.above hd 0

end MathLab.ElPaths

