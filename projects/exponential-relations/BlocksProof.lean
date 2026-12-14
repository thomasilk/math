module

public import BlocksQuestions
public import MathLab.BlockArray

@[expose] public section
noncomputable section
namespace BlocksProof
open MathLab MathLab.Outer MathLab.ExpCycle MathLab.ClosedTuples MathLab.ElPaths
open Complex (exp)

theorem controlled (t : ℂ) : BlocksQuestions.controlled t ↔ t ∈ A := by
  constructor
  · rintro ⟨s,hs,hu,h⟩
    exact ⟨s,⟨hs,hu⟩,h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs.finite,hs.output,h⟩

theorem ground : BlocksQuestions.L = L := by
  apply le_antisymm
  · apply sInf_le
    have ha : A ≤ L := le_iSup tower 0
    exact ⟨fun x h => ha ((controlled x).mp h),tower_complete⟩
  · apply le_sInf
    intro K h
    exact least_complete h.2 (fun x hx => h.1 x ((controlled x).mpr hx))


open MathLab.Blocks
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def form (p : BlocksQuestions.Equation I) : Form I :=
  ⟨p.k,p.other,p.z,p.a,p.coeff,p.nz,p.curve,p.directions,p.total⟩

def powers (p : BlocksQuestions.Powers I) : Powers I :=
  ⟨p.x,p.hx,p.k,p.other,p.e,p.pos,p.one,p.inj,p.a,p.alg,p.nz,p.total⟩

def row (p : BlocksQuestions.Row I) : Row I :=
  ⟨p.k,p.other,p.e,p.pos,p.one,p.inj,p.a,fun i => mem_algebraicClosure_iff.mpr (p.alg i),
    p.ha,p.bound,p.b,p.slope,mem_algebraicClosure_iff.mpr p.hb⟩

theorem classify (hd : BlocksQuestions.Discrepancy) : BlocksQuestions.Classification := by
  intro ι A hA p j
  rw [ground]
  exact classification (fun i => form (p i)) j hd

theorem coefficients (hd : BlocksQuestions.Discrepancy) : BlocksQuestions.Coefficients := by
  intro I hI p b hb he
  rw [ground] at hb
  apply (form p).coefficients hd _ he
  intro i d ht
  have hL : L ≤ constants d.val := fun _ hx => still_apply d hx
  let K := IntermediateField.extendScalars hL
  have hf : p.z p.k ∈ K := ht
  exact full_constants d.val _ (IsAlgebraic.tower_top_of_subalgebra_le
    (B := K.toSubalgebra) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hf)) (hb i))

theorem monomials (hd : BlocksQuestions.Discrepancy) : BlocksQuestions.Monomials := by
  intro ι A hA p j
  rw [ground]
  exact power_test (fun i => powers (p i)) j hd

theorem unique (hd : BlocksQuestions.Discrepancy) : BlocksQuestions.Unique := by
  intro I J hI hJ p q h
  exact (powers p).uniqueness (powers q) hd h

theorem solves_row (p : BlocksQuestions.Row I) (x : ℝ) :
    BlocksQuestions.solution p x ↔ 0 < x ∧ (row p).f x = 1 :=
  and_congr_right' sub_eq_iff_eq_add.symm

theorem positive : BlocksQuestions.Positive := by
  intro I hI p
  simp_rw [solves_row]
  exact (row p).solve

theorem real (hd : BlocksQuestions.Discrepancy) : BlocksQuestions.RealTest := by
  intro ι A hA p j x hx
  have h : x = fun i => (row (p i)).root := by
    funext i
    exact (row (p i)).solve.unique ((solves_row _ _).mp (hx i)) (row (p i)).spec
  rw [h,ground]
  exact address_test (fun i => row (p i)) j hd

theorem solves_series (r : ℝ) (n : ℕ) (x : ℝ) :
    BlocksQuestions.solves r n x ↔ 0 < x ∧ Series.level (n+2) r x = 1 := by
  unfold BlocksQuestions.solves Series.level Series.term
  apply and_congr_right'
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  push_cast
  constructor <;> intro h <;> linarith

theorem existence : BlocksQuestions.Existence := by
  intro r hr n
  simp_rw [solves_series]
  exact Series.solve (Nat.le_add_left 2 n) hr

theorem series (hd : BlocksQuestions.Discrepancy) : BlocksQuestions.Series := by
  intro ι n r x j hr ha hx
  have h : x = fun i => Series.root (hr i) (n i) := by
    funext i
    exact (Series.solve (Nat.le_add_left 2 (n i)) (hr i)).unique
      ((solves_series _ _ _).mp (hx i)) (Series.spec (hr i) _)
  rw [h,ground]
  exact Series.array n r hr j hd (fun i => mem_algebraicClosure_iff.mpr (ha i))

theorem asymptotic : BlocksQuestions.Asymptotic := by
  intro r hr x hx
  have h : x = Series.root hr := by
    funext n
    exact (Series.solve (Nat.le_add_left 2 n) hr).unique
      ((solves_series _ _ _).mp (hx n)) (Series.spec hr _)
  rw [h]
  have h0 := Series.rho_pos hr
  have h1 := Series.rho_lt_one hr
  exact ⟨Series.decreasing hr,Series.rho hr,
    ⟨h0,h1,Series.summable h0.le h1,Series.fixed hr⟩,
    fun z hz => Series.unique hr hz.1 hz.2.1 hz.2.2.2,Series.convergence hr,
    Series.summable_diff h0.le h1,sub_pos.mp (Series.denominator hr),Series.law hr⟩

theorem first (x : ℝ) : BlocksQuestions.solves 1 0 x ↔ 0 < x ∧ Real.exp x + Real.exp (x^2) = 3+x := by
  norm_num [BlocksQuestions.solves,Finset.sum_range_succ]

theorem seed (hd : BlocksQuestions.Discrepancy) : BlocksQuestions.Seed := by
  obtain ⟨x,hx,hu⟩ := existence 1 le_rfl 0
  have ha := (series hd (fun _ : Unit => 0) (fun _ => 1) (fun _ => x) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => by simpa using (isAlgebraic_one : IsAlgebraic ℚ (1:ℂ))) (fun _ => hx)).mpr (fun _ _ _ => Subsingleton.elim ..)
  let f (b : Bool) : Σ _ : Unit, Fin (0+2) := ⟨(),if b then 1 else 0⟩
  have hf : Function.Injective f := by
    intro i j h
    have h1 := congrArg (fun a : Σ _ : Unit, Fin (0+2) => a.2) h
    cases i <;> cases j <;> simp_all only [f, Bool.false_eq_true, ↓reduceIte]
    all_goals norm_num at h1
  refine ⟨x,⟨((first x).mp hx).1,((first x).mp hx).2,?_⟩,fun y h =>
    hu y ((first y).mpr ⟨h.1,h.2.1⟩)⟩
  convert ha.comp f hf using 1
  funext b
  cases b <;> simp [f]

#print axioms seed
#print axioms classify
#print axioms coefficients
#print axioms monomials
#print axioms unique
#print axioms positive
#print axioms real
#print axioms existence
#print axioms series
#print axioms asymptotic

end BlocksProof

