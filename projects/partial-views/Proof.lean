module

public import Questions
public import MathLab.InfoSharp
public import MathLab.InfoNormal
public import MathLab.InfoCorner
public import MathLab.InfoScale
public import MathLab.InfoEquality
public import MathLab.InfoTransfer
public import MathLab.InfoSix
public import MathLab.InfoThirtyTwo
public import MathLab.InfoPairTests

@[expose] public section
noncomputable section
namespace Proof
open MathLab.FiniteInfo
open scoped Classical

theorem measurementBound : Questions.MeasurementBound := by
  intro I A _ _ R _ op v f ho hv he x b hb
  have h : Compatible f op v :=
    ⟨⟨ho.1,ho.2⟩,fun i => ⟨(hv i).1,(hv i).2⟩,he⟩
  obtain ⟨p,_,_,_,hu,hl⟩ := h.one_letter x hb
  refine ⟨p.avg Menu.rate, fun n hn => ⟨hu n hn,?_⟩⟩
  obtain ⟨t,ht,hf,hr,hs⟩ := hl n
  exact ⟨fun j => (t j).set, fun j => h.menu_ne (t j), fun _ _ hj => ht hj, hf, hr, hs⟩

theorem sharp : Questions.Sharp := by
  intro m n hn w hw hw'
  obtain ⟨b,hb,hs,p,hp,hr⟩ := Bits.sharp m n hn w hw hw'
  obtain ⟨q,hq,hc,hm⟩ := (Bits.compatible m).best_nested (fun _ => false)
    (b := fun _ => b) (fun _ => hb)
  refine ⟨b,q.avg Menu.rate,hb,hr.trans (mul_le_mul_of_nonneg_left (hm p hp)
    (Nat.cast_nonneg n)),hs,fun k => ?_⟩
  obtain ⟨s,_,hf,he,_⟩ := (Bits.compatible m).round_nested hc hq k
  exact ⟨_,hf,he⟩

end Proof

#print axioms Proof.measurementBound
#print axioms Proof.sharp
#print axioms MathLab.FiniteInfo.Compatible.optimal
#print axioms MathLab.FiniteInfo.Compatible.test_sets
#print axioms MathLab.FiniteInfo.Compatible.functional_iff
#print axioms MathLab.FiniteInfo.Compatible.attain
#print axioms MathLab.FiniteInfo.Compatible.block_best
#print axioms MathLab.FiniteInfo.Compatible.eq_block
#print axioms MathLab.FiniteInfo.Compatible.congr
#print axioms MathLab.FiniteInfo.Compatible.refine
#print axioms MathLab.FiniteInfo.Compatible.half
#print axioms MathLab.FiniteInfo.Thin.equal_mass
#print axioms MathLab.FiniteInfo.Compatible.crossing
#print axioms MathLab.FiniteInfo.Compatible.unique_at
#print axioms MathLab.FiniteInfo.Compatible.ties_ray
#print axioms MathLab.FiniteInfo.Groups.normal
#print axioms MathLab.FiniteInfo.Groups.antitone
#print axioms MathLab.FiniteInfo.Groups.test_normal
#print axioms MathLab.FiniteInfo.Groups.best_coset
#print axioms MathLab.FiniteInfo.triangular_chain
#print axioms MathLab.FiniteInfo.triangular_bound
#print axioms MathLab.FiniteInfo.parallel_best
#print axioms MathLab.FiniteInfo.Compatible.rate_iff
#print axioms MathLab.FiniteInfo.Compatible.dominate
#print axioms MathLab.FiniteInfo.Compatible.nest
#print axioms MathLab.FiniteInfo.Compatible.one_letter
#print axioms MathLab.FiniteInfo.Bits.sharp
#print axioms MathLab.FiniteInfo.Corner.gap
#print axioms MathLab.FiniteInfo.Corner.impossible
#print axioms MathLab.FiniteInfo.Six.single
#print axioms MathLab.FiniteInfo.Six.symmetric
#print axioms MathLab.FiniteInfo.Six.six
#print axioms MathLab.FiniteInfo.Transfer.aggregate
#print axioms MathLab.FiniteInfo.Transfer.mean
#print axioms MathLab.FiniteInfo.Transfer.calibrate
#print axioms MathLab.FiniteInfo.Transfer.calibrated
#print axioms MathLab.FiniteInfo.Transfer.pure
#print axioms MathLab.FiniteInfo.Transfer.stretch

#print axioms MathLab.FiniteInfo.Pairs.bound
#print axioms MathLab.FiniteInfo.Pairs.attain
#print axioms MathLab.FiniteInfo.Pairs.five

#print axioms MathLab.FiniteInfo.Pairs.plan_upper
#print axioms MathLab.FiniteInfo.Pairs.plan_lower
#print axioms MathLab.FiniteInfo.Pairs.exact_plan

#print axioms MathLab.FiniteInfo.Pairs.cut_exists
#print axioms MathLab.FiniteInfo.Pairs.candidate_upper
#print axioms MathLab.FiniteInfo.Pairs.candidate_lower
#print axioms MathLab.FiniteInfo.Pairs.fast
#print axioms MathLab.FiniteInfo.Pairs.greatest
#print axioms MathLab.FiniteInfo.Pairs.same
#print axioms MathLab.FiniteInfo.Pairs.unequal

