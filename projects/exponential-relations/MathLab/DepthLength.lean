module

public import MathLab.DepthIndependent

@[expose] public section

noncomputable section
namespace MathLab.ElPaths
open Module Complex ExpCycle ClosedTuples



variable {i j k n : ℕ} {z : ℕ → ℂ}

theorem Walk.restrict (e : Walk z i j) {a b : ℕ} (h : i ≤ a) (h' : b ≤ j) :
    Walk z a b :=
  fun l h1 h2 => e l (le_trans h h1) (lt_of_lt_of_le h2 h')

theorem Walk.path (e : Walk z i j) (hi : z i ∈ Liouvillian) : Path z (Set.Icc i j) := by
  obtain ⟨n,hn⟩ := some_round.mp hi
  refine ⟨fun k hk => ?_,fun _ ha _ hb => e.restrict ha.1 hb.2⟩
  exact below_elementary _ (e.travel hn hk.1 hk.2)

theorem path_of_edges (e : ∀ i, Edge (z i) (z (i+1))) (h : z 0 ∈ Liouvillian) :
    Path z Set.univ := by
  have hw (i j : ℕ) : Walk z i j := fun k _ _ => e k
  exact ⟨fun k _ => ((hw 0 k).path h).elementary k ⟨Nat.zero_le _,le_rfl⟩,fun i _ j _ => hw i j⟩

variable (hd : Discrepancy)
include hd

/-- Sharp upper bound on the number of steps between any two visits. -/
theorem Walk.length (e : Walk z i j) (hi : z i ∈ stair n) (hj : z j ∈ stair n) :
    j ≤ i+n := by
  induction n generalizing i j with
  | zero =>
    by_contra! h
    exact e.one_algebraic hd h hi hj
  | succ n ih =>
    by_cases h : i < j
    · have h1 := e.between hd hi hj
      rcases descent hd n with hs|ht
      · have hh (k : ℕ) (ik : i ≤ k) (kj : k < j) : z k ∈ stair n :=
          hs _ _ (e k ik kj) (h1 k ik kj.le) (h1 _ (by omega) kj)
        have hu := ih (e.restrict le_rfl (show j-1 ≤ j by omega)) (hh i le_rfl h)
          (hh (j-1) (by omega) (by omega))
        omega
      · have hh (k : ℕ) (ik : i < k) (kj : k ≤ j) : z k ∈ stair n := by
          have he := e (k-1) (by omega) (by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
          exact ht _ _ he (h1 _ (by omega) (by omega)) (h1 k ik.le kj)
        have hu := ih (e.restrict (Nat.le_succ i) le_rfl) (hh _ (Nat.lt_succ_self i) h)
          (hh _ h le_rfl)
        omega
    · omega

/-- Starting at step n, all values from index n+1 on are jointly
algebraically independent over the whole field at step n. -/
theorem tail (e : ∀ i, Edge (z i) (z (i+1))) (h : z 0 ∈ stair n) :
    AlgebraicIndependent (stair n) (fun k : ℕ => z (n+1+k)) := by
  have hu : z 0 ∈ Liouvillian := by
    apply below_elementary n
    rw [← even_stair]
    exact stair_mono (by omega : n ≤ 2*n) h
  have hp := path_of_edges e hu
  have hh (k : ℕ) : z (n+1+k) ∉ stair n := by
    intro hk
    have hm := (hp.join 0 trivial _ trivial).length hd h hk
    omega
  let f (k : ℕ) : {i : ℕ // i ∈ (Set.univ : Set ℕ) ∧ z i ∉ stair n} :=
    ⟨n+1+k,trivial,hh k⟩
  exact (hp.above hd n).comp f (fun a b he => Nat.add_left_cancel (congrArg Subtype.val he))

theorem rounds_tail (e : ∀ i, Edge (z i) (z (i+1))) (h : z 0 ∈ rounds n) :
    AlgebraicIndependent (rounds n) (fun k : ℕ => z (2*n+1+k)) := by
  rw [← even_stair] at h ⊢
  exact tail hd e h

end MathLab.ElPaths

