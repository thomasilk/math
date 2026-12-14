module

public import MathLab.TwinFresh

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


variable {p : ℕ → Call} {S : Set ℕ}

/-- At one step the answer is new exactly when the direction is new. -/
theorem step_iff (r : Rigid M K) (hd : Discrepancy)
    (hs : Ready M p S) {i : ℕ} (hi : i ∈ S) :
    Transcendental (ledger M p (prior S i)) (p i).answer ↔
      (p i).z ∉ directions M p (prior S i) := by
  have hr := (hs.prefix i).rigid r
  constructor
  · intro ht hz
    exact ht (member_alg ((p i).both.mpr ⟨hr.inside hz,hr.outputs _ hz⟩).2)
  · intro hn ha
    exact hn ((hr.domain hd _).mpr ((p i).both.mp ⟨hs i hi,stage_closed ha⟩))

theorem answers_fresh (r : Rigid M K) (hs : Ready M p S)
    (hi : AlgebraicIndependent K (answers p S)) : Fresh M p S := by
  intro i h hmem
  obtain ⟨d,hk,he⟩ :=
    OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation hi
      (0 : Derivation ℚ K K) (fun j => if j.val = i then 1 else 0)
  have hm : K ≤ constants d := by
    intro a ha
    change d (algebraMap K ℂ ⟨a,ha⟩) = 0
    rw [hk]
    exact map_zero _
  have hprev : ledger M p (prior S i) ≤ constants d := by
    apply ((hs.prefix i).minimal r (constants_full d)).mpr
    exact ⟨hm,fun j hj => (he ⟨j,hj.1⟩).trans (ite_eq_right (Nat.ne_of_lt hj.2))⟩
  have ha : (p i).answer ∈ ledger M p (prior S i) :=
    ((p i).both.mpr ⟨inside_stage hmem,exp_stage hmem⟩).2
  have ha0 : d (p i).answer = 0 := hprev ha
  exact zero_ne_one (ha0.symm.trans ((he ⟨i,h⟩).trans (ite_eq_left rfl)))

theorem start (r : Rigid M K) (hk : Full K) (p : ℕ → Call) (S : Set ℕ) :
    ledger M p (prior S 0) = K := by
  have he : prior S 0 = ∅ := by ext i; simp [prior]
  simp only [he,ledger,directions,Set.image_empty,Submodule.span_empty,sup_bot_eq]
  exact (recover r hk).symm

theorem answers_independent (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (hs : Ready M p S) (h : Fresh M p S) : AlgebraicIndependent K (answers p S) := by
  let B (n : ℕ) := ledger M p (prior S n)
  let F (n : ℕ) := Subtype (fun _ : Unit => n ∈ S)
  let w (i : Σ n, F n) := (p i.1).answer
  have hb : Monotone B := fun _ _ he => ledger_mono M p
    (fun _ hi => ⟨hi.1,Nat.lt_of_lt_of_le hi.2 he⟩)
  have hw (n : ℕ) (i : F n) : w ⟨n,i⟩ ∈ B (n+1) :=
    available M p (i := n) (S := prior S (n+1)) ⟨i.property,Nat.lt_succ_self n⟩
  have hi (n : ℕ) : AlgebraicIndependent (B n) (fun i : F n => w ⟨n,i⟩) := by
    by_cases hn : n ∈ S
    · let _ : Unique (F n) := ⟨⟨⟨(),hn⟩⟩,fun i => Subtype.ext (Subsingleton.elim _ _)⟩
      exact algebraicIndependent_unique_type_iff.mpr ((step_iff r hd hs hn).mpr (h n hn))
    · let _ : IsEmpty (F n) := ⟨fun i => hn i.property⟩
      exact algebraicIndependent_empty_type
  have hall : AlgebraicIndependent (B 0) w := stack_all hb hw hi
  let f (i : S) : Σ n, F n := ⟨i,⟨(),i.property⟩⟩
  rw [show B 0 = K from start r hk p S] at hall
  exact hall.comp f (fun _ _ he => Subtype.ext (congrArg Sigma.fst he))

/-- All known sides can use arbitrary algebraic operations on earlier
results. Every chosen logarithm uses its actual branch in the test. -/
theorem recipe (r : Rigid M K) (hd : Discrepancy) (hk : Full K) (hs : Ready M p S) :
    AlgebraicIndependent K (answers p S) ↔ IndependentMod M (signals p S) :=
  ⟨fun h => (answers_fresh r hs h).independent,
    fun h => answers_independent r hd hk hs (fresh_of_independent h)⟩

end MathLab.Towers

