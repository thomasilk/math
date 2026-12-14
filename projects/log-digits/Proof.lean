module

public import Questions
public import MathLab.CodeCriterion
public import MathLab.ProfileCount

@[expose] public section

noncomputable section
namespace Proof
open MathLab MathLab.ClosedTuples MathLab.ExpCycle MathLab.LogCode
open Complex Function

variable {b : ℕ → ℕ} {x : ℕ → ℝ} {t : ℝ}

theorem reads : Questions.Reads b x ↔ Fits b x := by
  refine ⟨fun h => ⟨h.1,fun i => ?_⟩,fun h => ⟨h.bound,fun i => ⟨h.pos i,h.exp i⟩⟩⟩
  rw [letter,max_eq_left (h.2 (i+1)).1.le,← (h.2 i).2,Real.log_exp]

theorem names : Questions.Names b t ↔ Names b t := by
  unfold Questions.Names Names
  simp_rw [reads]

theorem root {r : ℝ} (h : Questions.IsRoot r) : r = seed := seed_exists.unique h seed_spec

theorem readable : Questions.Readable := by
  intro b
  simp_rw [names]
  exact bounded_iff b

theorem image : Questions.Image := by
  refine ⟨seed,⟨seed_spec,?_,?_,?_⟩,fun _ h => root h.1⟩
  · intro t
    simp_rw [names]
    exact has_name t
  · intro b h i
    exact congrFun (at_minimum (names.mp h)) i
  · intro t ht
    simp_rw [names]
    exact continuum ht

theorem cut_digits (t : ℝ) (n i : ℕ) (h : n ≤ i) : (cut t n).val i = 0 := by
  induction n generalizing t i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i => exact ih _ _ (by omega)

theorem approximation : Questions.Approximation := by
  intro r hr
  rw [root hr]
  intro t ht n
  exact ⟨_,_,names.mpr (names_word (cut t (n+1))),cut_digits _ _,below ht _,error ht n⟩

theorem periodic (hd : Questions.Discrepancy) : Questions.Periodic := by
  let f (b : {b : ℕ → ℕ // Questions.Repeats b}) : Word := ⟨b.val,suffix_finite.mpr b.property⟩
  have hi : Injective f := by
    intro b c h
    have hh := congrArg Subtype.val h
    exact Subtype.ext hh
  exact ⟨X ∘ f,fun b => names.mpr (names_word (f b)),(independent hd).comp f hi⟩

theorem collision (hd : Questions.Discrepancy) : Questions.Collision :=
  fun _ _ _ h h' => periodic_unique hd (names.mp h) (names.mp h')

theorem aperiodic (hd : Questions.Discrepancy) : Questions.Aperiodic :=
  fun _ _ h => never_repeats hd (names.mp h)

theorem recurrence (hd : Questions.Discrepancy) : Questions.NoRecurrence := by
  intro b t h ht m p q hq N
  by_contra! hh
  exact no_recurrence hd (names.mp h) ht p hq (Filter.eventually_atTop.mpr ⟨N,hh⟩)

theorem greedy_exists : Questions.Greedy := by
  intro r hr
  rw [root hr]
  exact fun _ ht => ⟨reads.mpr (fits_greedy ht),greedy_bound ht⟩

theorem two (hd : Questions.Discrepancy) : Questions.Two := by
  intro r hr
  rw [root hr]
  exact LogCode.two hd

theorem tail_test (hd : Questions.Discrepancy) : Questions.TailTest := by
  intro ι t ht hn b x h h0 n
  refine (prefix_test hd ht hn (fun i => reads.mp (h i)) h0 n).trans ?_
  exact ⟨fun hi i j he hh => hi ((same_address _ _).mpr ⟨he,hh⟩),
    fun hi i j he => (same_address _ _).mp he |>.elim (hi i j)⟩

theorem edge_of {x y : ℂ} (h : Questions.related x y) : Edge x y :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem path (hd : Questions.Discrepancy) : Questions.Path := by
  intro z hz e
  have hp := ElPaths.path_of_edges (z := z) (fun i => edge_of (e i)) hz
  refine ⟨fun i j => hp.at_most_one hd trivial trivial,?_⟩
  let f (i : {i : ℕ // z i ∉ Numbers}) :
      {j : ℕ // j ∈ (Set.univ : Set ℕ) ∧ z j ∉ Numbers} := ⟨i.val,trivial,i.property⟩
  have hi : Injective f := by
    intro i j h
    have hh := congrArg Subtype.val h
    exact Subtype.ext hh
  exact (hp.independent hd).comp f hi

theorem same_rounds (d : ℕ) : Questions.rounds d = ElPaths.rounds d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Questions.rounds,ih]
    rfl

theorem cutoff (hd : Questions.Discrepancy) : Questions.Cutoff := by
  intro d z
  rw [same_rounds]
  exact fun h e => ElPaths.rounds_tail hd (z := z) (fun i => edge_of (e i)) h

theorem sharp : Questions.Sharp := by
  intro r hr d
  rw [root hr,same_rounds]
  exact ⟨beforeTwo d,(before_bounds d).1,(before_bounds d).2,(LogCode.sharp d).1,
    reaches_two d,(LogCode.sharp d).2⟩

open MathLab.ElPaths MathLab.ElPaths.Levels

variable {w : ℕ → ℂ} {c : ℕ → ℕ} {y : ℂ} {i : ℕ}

theorem same_stage (k : ℕ) : Questions.stage k = stair k := by
  change (if k%2 = 0 then Questions.rounds (k/2) else
    ClosedTuples.stage (Questions.rounds (k/2)).toSubmodule) = _
  rw [same_rounds]
  rfl

theorem first : Questions.First y i ↔ At y i := by
  unfold Questions.First
  simp_rw [same_stage]
  exact ⟨fun h => ⟨(h i).mpr le_rfl,fun {k} hk => (h k).mp hk⟩,
    fun h _ => ⟨fun m => h.min m,fun m => h.le m⟩⟩

theorem cost : Questions.Cost y i ↔ Cost y i := by
  unfold Questions.Cost
  simp_rw [same_rounds]
  exact ⟨fun h => ⟨(h i).mpr le_rfl,fun {k} hk => (h k).mp hk⟩,
    fun h _ => h.le_iff.symm⟩

theorem tracks : Questions.Tracks w c ↔ Tracks w c := by
  unfold Questions.Tracks Tracks
  simp_rw [cost]

theorem chain : Questions.Chain w ↔ ∀ n, Edge (w n) (w (n+1)) :=
  ⟨fun h n => edge_of (h n),fun h n =>
    ⟨(h n).source,(h n).target,(h n).forward,(h n).backward⟩⟩

theorem occurs : Questions.CanOccur c ↔ CanOccur c := by
  unfold Questions.CanOccur CanOccur
  simp_rw [tracks,chain]

theorem everywhere_iff : Questions.Everywhere c ↔ Everywhere c := by
  constructor
  · intro h t u ht hu N
    obtain ⟨v,hl,hh,hg,he⟩ := h seed seed_spec t u ht hu N
    exact ⟨v,hl,hh,hg,tracks.mp he⟩
  · intro h r hr
    rw [root hr]
    intro t u ht hu N
    obtain ⟨v,hl,hh,hg,he⟩ := h t u ht hu N
    exact ⟨v,hl,hh,hg,tracks.mpr he⟩

theorem right_prefix : Questions.Prefix := by
  intro r t hr
  rw [root hr]
  exact digits_right

theorem profiles (hd : Questions.Discrepancy) : Questions.Profiles := by
  intro z e h
  obtain ⟨a,ha,hh⟩ := Levels.complete hd (chain.mp e) h
  exact ⟨a,ha,fun n => first.mpr (hh n)⟩

theorem realizations (hd : Questions.Discrepancy) : Questions.Realizations := by
  intro a
  constructor
  · intro h r hr
    rw [root hr]
    intro t u ht hu N
    obtain ⟨v,hl,hv,hg,he⟩ := hidden hd (a:=a) h t u ht hu N
    exact ⟨v,hl,hv,hg,fun n => first.mpr (he n)⟩
  · intro h
    obtain ⟨v,hl,_,_,he⟩ := h seed seed_spec seed 2 le_rfl
      (by linarith [seed_bounds.2]) 0
    exact (allowed hd (a:=a)).mp ⟨_,(fits_greedy hl.le).edges,fun n => first.mp (he n)⟩

theorem prediction (hd : Questions.Discrepancy) : Questions.Prediction := by
  intro z e d b h h'
  obtain ⟨hb,hc⟩ := predict hd (chain.mp e) (cost.mp h) (cost.mp h')
  exact ⟨hb,tracks.mpr hc⟩

theorem returns (hd : Questions.Discrepancy) : Questions.Returns := by
  intro z e d b h h' n
  rw [same_rounds]
  exact ⟨exit_round hd (chain.mp e) (cost.mp h) (cost.mp h') n,
    one_location hd (chain.mp e) (cost.mp h) (cost.mp h') n⟩

theorem earliest (hd : Questions.Discrepancy) : Questions.Earliest := by
  intro z e d b h h' n
  rw [same_rounds]
  exact independence hd (chain.mp e) (cost.mp h) (cost.mp h') n

theorem universal (hd : Questions.Discrepancy) : Questions.Universal :=
  fun _ _ h => everywhere_iff.mpr (Levels.everywhere hd h)

theorem classify (hd : Questions.Discrepancy) : Questions.Classification :=
  fun _ => occurs.trans (exact_profiles hd)

theorem indistinguishable (hd : Questions.Discrepancy) : Questions.Indistinguishable :=
  fun _ => occurs.trans ((exact_dense hd).trans everywhere_iff.symm)

theorem fixedCount (hd : Questions.Discrepancy) : Questions.Fixed := by
  intro d
  simp_rw [occurs]
  exact fixed_count hd d

theorem totalCount (hd : Questions.Discrepancy) : Questions.Total := by
  intro d
  simp_rw [occurs]
  exact square_count hd d

theorem algebraicInput (hd : Questions.Discrepancy) : Questions.AlgebraicInput :=
  fun _ _ h h0 => (reads.mp h).from_alg hd h0

end Proof

#print axioms Proof.readable
#print axioms Proof.image
#print axioms Proof.approximation
#print axioms Proof.greedy_exists
#print axioms Proof.sharp
#print axioms Proof.right_prefix
#print axioms Proof.periodic
#print axioms Proof.collision
#print axioms Proof.aperiodic
#print axioms Proof.recurrence
#print axioms Proof.two
#print axioms Proof.tail_test
#print axioms Proof.path
#print axioms Proof.cutoff
#print axioms Proof.profiles
#print axioms Proof.realizations
#print axioms Proof.prediction
#print axioms Proof.returns
#print axioms Proof.earliest
#print axioms Proof.universal
#print axioms Proof.classify
#print axioms Proof.indistinguishable
#print axioms Proof.fixedCount
#print axioms Proof.totalCount
#print axioms Proof.algebraicInput

