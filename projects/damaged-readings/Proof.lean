module

public import Questions
public import MathLab.RecoverTwo
public import MathLab.RecoverJet
public import MathLab.RecoverSix
public import MathLab.RecoverMiddle

@[expose] public section
noncomputable section
namespace Proof
open MathLab.Recovery Module Polynomial Finset
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

omit [Fintype I] in
theorem values (A : Motion K I) (y : K) : Questions.value A.vectors y = A.plane y := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h => h
  exact fun _ h => Submodule.subset_span h

omit [Fintype I] in
theorem parts (A : Motion K I) (d : ℤ) : Questions.sections A.vectors d = A.parts 0 d := by
  have he (f : Curve K I) :
      (f ∈ A.vectors ∧ Questions.bounded f d) ↔ f ∈ A.parts 0 d := by
    rw [A.mem_parts,and_comm]
    simp only [Pi.zero_apply,add_zero]
    rfl
  exact le_antisymm (Submodule.span_le.mpr fun f h => (he f).mp h)
    (fun f h => Submodule.subset_span ((he f).mpr h))

omit [Fintype I] in
theorem lose (s : Finset K) (W : Reports K I) (A : Motion K I) :
    Questions.loss s W A.vectors = A.errors s W := by
  unfold Questions.loss Motion.errors
  refine sum_congr rfl fun a _ => ?_
  rw [values]
  rfl

omit [Fintype I] in
theorem vis (s : Finset K) (W : Reports K I) (y : K) (P : Space K I) (d : ℕ) :
    Questions.visible s W y P d = inside s W 0 y P d := by
  have h (f : Curve K I) : Questions.allowed s W d f ↔ affordable s W 0 d f := by
    simp only [affordable,Pi.zero_apply,add_zero]
    rfl
  rw [Questions.visible,generators]
  simp only [h]
  rfl

theorem total_bill (s : Finset K) (W : Reports K I) (y : K) (P : Space K I) :
    (Questions.bill s W y P:ℤ) = forced s W 0 0 y P := by
  have h : Questions.bill s W y P + tally s W 0 0 y P s.card = s.card * finrank K P := by
    rw [Questions.bill,tally,← sum_add_distrib]
    have e (i : ℕ) : (i:ℤ) - (↑(0:ℕ):ℤ) = i := by omega
    calc
      _ = ∑ _i ∈ range s.card, finrank K P := by
        refine sum_congr rfl fun i _ => ?_
        rw [vis,e]
        exact Nat.sub_add_cancel (Submodule.finrank_mono stay_in)
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  rw [invoice_optimal (by intro i; simp),invoice,show width s 0 = s.card by simp [width],
    show (s.card:ℤ) - (↑(0:ℕ):ℤ) = s.card by omega,mul_comm,← Nat.cast_mul,← h,
    Nat.cast_add,add_sub_cancel_right]

theorem check_model (s : Finset K) (W : Reports K I) (y : K)
    (A : Motion K I) (c : ℕ) :
    (∀ d : ℤ, (finrank K (A.plane y):ℤ)*(d+1) -
      finrank K (Questions.sections A.vectors d) + Questions.loss s W A.vectors ≤ (c:ℤ)) ↔
    A.price s W 0 ≤ (c:ℤ) := by
  constructor
  · intro h
    specialize h (A.full 0 0).choose
    rw [A.rank_eq,parts,lose] at h
    exact h
  intro h d
  rw [A.rank_eq,parts,lose]
  have hl := A.lower 0 d
  exact (show A.deficit 0 d + A.errors s W ≤ A.price s W 0 from add_le_add_left hl _).trans h

theorem exactCost : Questions.ExactCost := by
  intro F J _ _ s W y P c
  rw [← Int.ofNat_le,total_bill]
  obtain ⟨⟨A,hA,hp⟩,hmin⟩ := forced_optimum (r := 0) (m := 0) (by intro i; simp) s W y P
  constructor
  · rintro ⟨V,hc,hv,he⟩
    let B : Motion F J := ⟨V,hc⟩
    have hx : B.plane y = P := (values B y).symm.trans hv
    rw [← hx] at he
    exact (hmin B hx).trans ((check_model s W y B c).mp he)
  intro h
  refine ⟨A.vectors,A.cancel,(values A y).trans hA,?_⟩
  rw [← hA]
  exact (check_model s W y A c).mpr (hp.le.trans h)

theorem pointMatters : Questions.PointMatters := by
  refine ⟨Two.sites,Two.reports,Two.diagonalLine,rfl,Two.dim_line,?_,?_⟩
  · apply Int.ofNat_inj.mp
    rw [total_bill,Two.prices.1]
    rfl
  · apply Int.ofNat_inj.mp
    rw [total_bill,Two.prices.2]
    rfl

end Proof


#print axioms Proof.exactCost
#print axioms Proof.pointMatters
#print axioms MathLab.Recovery.readout
#print axioms MathLab.Recovery.difference
#print axioms MathLab.Recovery.uniform_rank
#print axioms MathLab.Recovery.root_test
#print axioms MathLab.Recovery.dual
#print axioms MathLab.Recovery.conservation
#print axioms MathLab.Recovery.no_shift
#print axioms MathLab.Recovery.alternatives
#print axioms MathLab.Recovery.all_answers
#print axioms MathLab.Recovery.plateau
#print axioms MathLab.Recovery.classification
#print axioms MathLab.Recovery.unique
#print axioms MathLab.Recovery.decode
#print axioms MathLab.Recovery.diagonal
#print axioms MathLab.Recovery.Five.exercise
#print axioms MathLab.Recovery.directed
#print axioms MathLab.Recovery.contract
#print axioms MathLab.Recovery.local_bound
#print axioms MathLab.Recovery.middle
#print axioms MathLab.Recovery.stable
#print axioms MathLab.Recovery.shared
#print axioms MathLab.Recovery.simultaneous
#print axioms MathLab.Recovery.preserves_curve
#print axioms MathLab.Recovery.width_iff
#print axioms MathLab.Recovery.reserve
#print axioms MathLab.Recovery.recover_machine
#print axioms MathLab.Recovery.identify_machine
#print axioms MathLab.Recovery.decode_table
#print axioms MathLab.Recovery.by_rank
#print axioms MathLab.Recovery.Six.exercise
#print axioms MathLab.Recovery.Motion.increase
#print axioms MathLab.Recovery.Motion.constant
#print axioms MathLab.Recovery.Motion.at_height
#print axioms MathLab.Recovery.Motion.outlay
#print axioms MathLab.Recovery.Motion.full_charge
#print axioms MathLab.Recovery.Motion.lower
#print axioms MathLab.Recovery.best_value
#print axioms MathLab.Recovery.exact_price
#print axioms MathLab.Recovery.optimal
#print axioms MathLab.Recovery.margin
#print axioms MathLab.Recovery.unique_motion
#print axioms MathLab.Recovery.jump_bound
#print axioms MathLab.Recovery.possible_iff
#print axioms MathLab.Recovery.Motion.large
#print axioms MathLab.Recovery.Motion.extended_plane
#print axioms MathLab.Recovery.increment_bound
#print axioms MathLab.Recovery.no_extension
#print axioms MathLab.Recovery.lower_area
#print axioms MathLab.Recovery.forced_optimum
#print axioms MathLab.Recovery.generators
#print axioms MathLab.Recovery.add_direction
#print axioms MathLab.Recovery.climb
#print axioms MathLab.Recovery.every_rank
#print axioms MathLab.Recovery.all_optima
#print axioms MathLab.Recovery.alternative
#print axioms MathLab.Recovery.winner
#print axioms MathLab.Recovery.dichotomy
#print axioms MathLab.Recovery.optimal_places
#print axioms MathLab.Recovery.limit_invoice
#print axioms MathLab.Recovery.invoice_optimal
#print axioms MathLab.Recovery.Two.prices

