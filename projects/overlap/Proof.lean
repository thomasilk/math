module

public import Questions
public import MathLab.TwinPair
public import MathLab.TwinDisjoint
public import MathLab.TwinDelay
public import MathLab.TwinMerge

@[expose] public section
noncomputable section
namespace Proof

open MathLab MathLab.ExpCycle MathLab.ClosedTuples MathLab.ElPaths MathLab.Towers
open Complex (exp)

variable {M : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}

theorem rigid (h : Questions.Rigid M K) : Rigid M K := ⟨h.1,h.2.1,h.2.2⟩

theorem to_rigid (h : Rigid M K) : Questions.Rigid M K := ⟨h.inside,h.outputs,h.kill⟩

theorem high (K : IntermediateField ℚ ℂ) : Questions.upper K = up K := by
  unfold Questions.upper up
  congr 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Questions.higher,ih]
    rfl

theorem low (K : IntermediateField ℚ ℂ) : Questions.lowerField K = down K := by
  unfold Questions.lowerField down
  congr 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Questions.lower,ih]
    rfl

theorem apart {B : IntermediateField ℚ ℂ} (h : B ≤ K) (k : B ≤ L) :
    Questions.Apart B K L ↔ (IntermediateField.extendScalars h).LinearDisjoint
      (IntermediateField.extendScalars k) :=
  ⟨fun ⟨_,_,ht⟩ => ht,fun ht => ⟨h,k,ht⟩⟩

theorem reconstruction : Questions.Reconstruction :=
  fun _ _ h hk => recover (rigid h) hk

theorem joint : Questions.Joint :=
  fun _ _ _ _ r s => ⟨Towers.joint (rigid r) (rigid s),to_rigid (join_pair (rigid r) (rigid s))⟩

theorem common (hd : Questions.Discrepancy) : Questions.Common :=
  fun _ _ _ _ r s hk hl => ⟨Towers.common (rigid r) (rigid s) hd hk hl,
    to_rigid (meet (rigid r) (rigid s) hd)⟩

theorem modularity (hd : Questions.Discrepancy) : Questions.Modularity :=
  fun _ _ _ _ _ _ r s t hb h => modular (rigid r) (rigid s) (rigid t) hd hb h

theorem compatible (hd : Questions.Discrepancy) : Questions.Compatible :=
  fun _ _ _ _ r s => glue (rigid r) (rigid s) hd

theorem shared (hd : Questions.Discrepancy) : Questions.SharedBase :=
  fun _ _ _ _ r s hk hl =>
    ⟨inf_le_left,inf_le_right,over_intersection (rigid r) (rigid s) hd hk hl⟩

theorem relative (hd : Questions.Discrepancy) : Questions.RelativeTest :=
  fun _ _ _ _ _ _ r s t hb hk hl =>
    (apart hk hl).trans (disjoint_iff (rigid r) (rigid s) (rigid t) hd hb hk hl)

theorem cheng (hd : Questions.Discrepancy) : Questions.Cheng := by
  rw [Questions.Cheng,high,low]
  exact ⟨le_up _,le_down _,Towers.cheng hd⟩

theorem towers (hd : Questions.Discrepancy) : Questions.RelativeTowers := by
  intro M K r hk
  rw [high,low]
  exact ⟨⟨le_up _,le_down _,disjoint (rigid r) hd hk⟩,intersection (rigid r) hd hk,
    crossing (rigid r) hd hk⟩

theorem both (hd : Questions.Discrepancy) : Questions.Both := by
  intro I J u v
  rw [high,low]
  exact two_towers hd

theorem separation (hd : Questions.Discrepancy) : Questions.Separation := by
  intro M K r hk I u
  rw [high,low]
  exact distinct_over_logs (rigid r) hd hk

theorem exponentials (hd : Questions.Discrepancy) : Questions.Exponentials := by
  intro I u
  rw [high,low]
  intro h
  exact (exp_over_logs numbers_rigid hd numbers_full h).trans no_shift

theorem recipe (hd : Questions.Discrepancy) : Questions.Recipe :=
  fun _ _ r hk _ _ h => Towers.recipe (rigid r) hd hk h

theorem absolute (hd : Questions.Discrepancy) : Questions.Absolute :=
  fun _ _ h => (Towers.recipe numbers_rigid hd numbers_full h).trans no_shift

theorem optimal (hd : Questions.Discrepancy) : Questions.Optimal :=
  fun _ _ r hk _ _ h => Towers.optimal (rigid r) hd hk h

theorem compare (hd : Questions.Discrepancy) : Questions.Compare := by
  intro M K r hk p q S T hp hq
  have r' := rigid r
  have hs : Ready M p S := hp
  have ht : Ready M q T := hq
  exact ⟨overlap r' hd hs ht,Towers.compare r' hd hs ht,
    (apart (base_in r' p S) (base_in r' q T)).trans (disjoint_recipes r' hd hk hs ht),
    ⟨inf_le_left,inf_le_right,over_common r' hd hs ht⟩⟩

theorem histories (hd : Questions.Discrepancy) : Questions.Histories :=
  ⟨Branch.injective hd,Branch.nonzero hd⟩

theorem forest (hd : Questions.Discrepancy) : Questions.Forest := by
  intro K h
  rw [low]
  intro h' I p a b
  exact Branch.test hd h h' p a b

theorem delay (hd : Questions.Discrepancy) : Questions.Delay :=
  fun p a c b d => Branch.delay hd p a c b d

theorem prefixes (hd : Questions.Discrepancy) : Questions.Prefixes :=
  fun p b d => Branch.prefixes hd p b d

theorem relations (hd : Questions.Discrepancy) : Questions.Relations := by
  rw [Questions.Relations,low]
  intro I J _ _ p m c
  exact Branch.merge hd p m c

#print axioms reconstruction
#print axioms joint
#print axioms common
#print axioms modularity
#print axioms compatible
#print axioms shared
#print axioms relative
#print axioms cheng
#print axioms towers
#print axioms both
#print axioms separation
#print axioms exponentials
#print axioms recipe
#print axioms absolute
#print axioms optimal
#print axioms compare
#print axioms histories
#print axioms forest
#print axioms delay
#print axioms prefixes
#print axioms relations

end Proof

