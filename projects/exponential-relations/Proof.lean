module

public import Questions
public import MathLab.FieldAll
public import MathLab.FieldOmega
public import MathLab.FieldBinomials

@[expose] public section

noncomputable section
namespace Proof
open Complex MathLab MathLab.ClosedTuples MathLab.ExpCycle


theorem envelope : Questions.Envelope A := by
  intro u
  constructor
  · rintro ⟨s,hs,hh⟩
    exact ⟨s,hs.finite,hs.output,hh⟩
  · rintro ⟨s,hs,he,hh⟩
    exact ⟨s,⟨hs,he⟩,hh⟩

theorem unique {K : IntermediateField ℚ ℂ} (h : Questions.Envelope K) : K = A := by
  ext a
  exact (h a).trans (envelope a).symm

theorem field_exists : Questions.FieldExists :=
  ⟨A, ⟨envelope,fun _ => algebraic_mem,fun _ => logarithm_mem⟩,fun _ h => unique h.1⟩

theorem log_test : Questions.LogTest := by
  intro hd ι z hz
  refine (log_iff hd (fun i => (envelope _).mpr (hz i))).trans ?_
  rw [independentMod_iff]
  exact ⟨fun h T m hh => h T m ((Liouvillian_complete.2 _).mpr hh),
    fun h T m hh => h T m ((Liouvillian_complete.2 _).mp hh)⟩

theorem exp_test : Questions.ExpTest := by
  intro hd K hK ι z hz
  obtain rfl := unique hK
  exact (exp_iff hd hz).trans independentMod_iff

theorem recover : Questions.Recovery := by
  intro hd x
  exact (two_tests hd x).trans (and_congr (envelope _) (envelope _))

theorem log_relations : Questions.AllLogRelations :=
  fun hd _ _ hz => affine_ideal hd (fun i => (envelope _).mpr (hz i))

theorem exp_relations : Questions.AllExpRelations := by
  intro hd K hK ι z hz
  obtain rfl := unique hK
  exact binomial_span hd hz

theorem lines : Questions.Lines := by
  intro hd ι z hz
  have he : {u : ℂ | Questions.controlled (exp u)} = (W : Set ℂ) :=
    Set.ext (fun u => (envelope _).symm)
  rw [he] at hz
  exact lines_iff hd hz

theorem start : Questions.Start := seed_exists

theorem word_eq : Questions.atWord seed = nodes := by
  funext w
  unfold Questions.atWord nodes
  congr 1
  induction w with
  | nil => rfl
  | cons n w h => rw [Questions.values, MathLab.ClosedTuples.tree, h]

theorem tree : Questions.Tree := by
  intro hd t ht he
  have h : t = seed := seed_exists.unique ⟨ht,he⟩ seed_spec
  subst t
  rw [word_eq]
  exact tree_independent hd

theorem first_eq : Questions.upper seed 0 = waves nodes := by
  change waves (Questions.atWord seed) = _
  rw [word_eq]

theorem upper_mem (n : ℕ) : ∀ i, Questions.upper seed n i ∈ height A (n+1) := by
  induction n with
  | zero =>
    rw [first_eq]
    intro i
    exact exp_stage (N := A.toSubmodule) (lift_mem (fun j => W_mem_A (node_log j)) i.val)
  | succ n ih =>
    intro i
    exact exp_stage (N := (height A (n+1)).toSubmodule) (lift_mem ih i.val)

theorem upper_ind (hd : Questions.Discrepancy) (n : ℕ) :
    AlgebraicIndependent (height A n) (Questions.upper seed n) := by
  induction n with
  | zero =>
    rw [first_eq]
    exact waves_independent hd node_log (tree_independent hd)
  | succ n ih =>
    exact lift_independent hd ((rigid_A hd).next n) (upper_mem n) ih
      (fun i : Questions.Level (n+1) => i.val) Subtype.val_injective (fun i => i.property)

theorem all_heights : Questions.AllHeights := by
  intro hd t ht he
  have h : t = seed := seed_exists.unique ⟨ht,he⟩ seed_spec
  subst t
  rw [word_eq]
  exact together node_log (tree_independent hd) (stack_all (w := Questions.allUpper seed)
    (height_mono A) upper_mem (upper_ind hd))

end Proof

#print axioms Proof.field_exists
#print axioms Proof.log_test
#print axioms Proof.exp_test
#print axioms Proof.recover
#print axioms Proof.log_relations
#print axioms Proof.exp_relations
#print axioms Proof.lines
#print axioms Proof.start
#print axioms Proof.tree
#print axioms Proof.all_heights
#print axioms MathLab.ClosedTuples.Rigid.mixed_iff
#print axioms MathLab.ClosedTuples.Rigid.expand
#print axioms MathLab.ClosedTuples.Rigid.domain
#print axioms MathLab.ClosedTuples.many_independent_iff
#print axioms MathLab.ClosedTuples.Forest.independent
#print axioms MathLab.ClosedTuples.omega_families
#print axioms MathLab.ClosedTuples.hyperplanes
#print axioms MathLab.ClosedTuples.waves_all

