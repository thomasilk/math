/-
Each exported theorem in this file takes the exact discrepancy
statement as its first argument. No solution file or other external
theorem is imported here. Read README.md for the separate proof
application and independent check.
-/
module

public import MathLab.CycleExample
public import MathLab.CycleRelations
public import MathLab.CycleLambert
public import Proof
public import MathLab.CodeCriterion
public import MathLab.CodeSharp
public import OutsideProof
public import BlocksProof

namespace MathLab.ExpCycle.Client
open Complex

variable (input : Discrepancy)
include input

public theorem test {ι : Type} (z : ι → ℂ) (hz : ∀ i, z i ∈ universePoints) :
    AlgebraicIndependent Liouvillian z ↔ DifferentLines z :=
  classification input hz

public theorem relations {ι : Type} (z : ι → ℂ) (hz : ∀ i, z i ∈ universePoints) :
    RingHom.ker (MvPolynomial.aeval (R := Liouvillian) z) = Ideal.span (linearPairs z) :=
  all_relations input hz

public theorem normalized_values :
    AlgebraicIndependent Liouvillian (fun i : normalized => (i : ℂ)) :=
  normalized_independent input

public theorem same_degree {d : ℕ} (hd : d ≠ 0) :
    AlgebraicIndependent Liouvillian (fun i : rootsOfDegree d => (i : ℂ)) :=
  roots_independent input hd

public theorem W : AlgebraicIndependent Liouvillian (fun i : lambert => (i : ℂ)) :=
  lambert_all input

public theorem cycles :
    AlgebraicIndependent Liouvillian (fun i : Function.periodicPts exp => (i : ℂ)) :=
  periodic_exp input

public theorem real_example {z : ℝ × ℝ} (h : system z) :
    AlgebraicIndependent Liouvillian (fun i : ({(z.1 : ℂ),(z.2 : ℂ)} : Set ℂ) => (i : ℂ)) :=
  h.independent input

end MathLab.ExpCycle.Client

namespace MathLab.ClosedTuples.Client
open Complex ExpCycle

variable (input : Discrepancy)
include input

public theorem logs {ι : Type} (z : ι → ℂ) (h : ∀ i, exp (z i) ∈ A) :
    AlgebraicIndependent Liouvillian z ↔ Products Liouvillian (exp ∘ z) :=
  log_products_iff input h

public theorem exponentials {ι : Type} (z : ι → ℂ) (h : ∀ i, z i ∈ A) :
    AlgebraicIndependent A (exp ∘ z) ↔ IndependentMod W z :=
  exp_iff input h

public theorem log_relations {ι : Type} (z : ι → ℂ) (h : ∀ i, exp (z i) ∈ A) :
    RingHom.ker (MvPolynomial.aeval (R := Liouvillian) z) = Ideal.span (affineRelations z) :=
  affine_ideal input h

public theorem exp_relations {ι : Type} (z : ι → ℂ) (h : ∀ i, z i ∈ A) :
    LinearMap.ker (MvPolynomial.aeval (R := A) (exp ∘ z)).toLinearMap =
      Submodule.span A (binomials z) := binomial_span input h

public theorem recovery (x : ℂ) :
    x ∈ Liouvillian ↔ exp x ∈ A ∧ exp (x^2) ∈ A := two_tests input x

public theorem lines {ι : Type} (z : ι → ℂ) (hz : ∀ i, exp (z i) ∈ E) :
    AlgebraicIndependent Liouvillian z ↔
      (∀ i, exp (z i) ∉ Liouvillian) ∧ (∀ i j, i ≠ j → exp (z i) / exp (z j) ∉ Liouvillian) :=
  lines_iff input hz

public theorem forest {ι : Type} {z : ι → ℂ} (f : Forest z) :
    AlgebraicIndependent Liouvillian z := f.independent input

public theorem together :
    AlgebraicIndependent Liouvillian (Sum.elim (stackValues (waves nodes)) nodes) :=
  tree_all input

public theorem heights (t : ℝ) (ht : 0 < t) (he : Real.exp t = t + 2) :
    AlgebraicIndependent Questions.F (Sum.elim (Questions.allUpper t) (Questions.atWord t)) :=
  Proof.all_heights input t ht he

end MathLab.ClosedTuples.Client

namespace MathLab.LogCode.Client
open Complex Function ExpCycle ClosedTuples

variable (input : Discrepancy)
include input

public theorem infinite_family :
    AlgebraicIndependent Liouvillian (fun w : Word => (X w : ℂ)) :=
  independent input

public theorem repeats {b c : ℕ → ℕ} {t : ℝ} (ha : Names b t) (hb : Names c t)
    (hra : Repeats b) (hrb : Repeats c) : b = c :=
  periodic_unique input ha hb hra hrb

public theorem nonrepeating {b : ℕ → ℕ} {t : ℝ}
    (h : Names b t) (ht : (t : ℂ) ∈ Liouvillian) : ¬ Repeats b :=
  never_repeats input h ht

public theorem two_orbit :
    AlgebraicIndependent Numbers (fun n : ℕ => (orbit 2 (n+1) : ℂ)) := two input

public theorem many_orbits {ι : Type} {t : ℂ} (ht : t ∈ Numbers) (hn : t ≠ 0)
    {b : ι → ℕ → ℕ} {x : ι → ℕ → ℝ} (h : ∀ i, Fits (b i) (x i))
    (h0 : ∀ i, (x i 0 : ℂ) = t) (n : ι → ℕ) :
    AlgebraicIndependent (H 1) (fun i => (x i (n i+2) : ℂ)) ↔
      Injective (fun i => address (b i) (n i)) :=
  prefix_test input ht hn h h0 n

public theorem paths {z : ℕ → ℂ} {I : Set ℕ} (p : ElPaths.Path z I) :
    AlgebraicIndependent Numbers (fun i : {i : ℕ // i ∈ I ∧ z i ∉ Numbers} => z i) :=
  p.independent input

public theorem visits {z : ℕ → ℂ} {i j d : ℕ} (e : ElPaths.Walk z i j)
    (hi : z i ∈ ElPaths.stair d) (hj : z j ∈ ElPaths.stair d) :
    j ≤ i + d := e.length input hi hj

public theorem cutoff {z : ℕ → ℂ} {d : ℕ} (e : ∀ i, Edge (z i) (z (i+1)))
    (h : z 0 ∈ ElPaths.rounds d) :
    AlgebraicIndependent (ElPaths.rounds d) (fun k : ℕ => z (2*d+1+k)) :=
  ElPaths.rounds_tail input e h

public theorem no_recurrence {b : ℕ → ℕ} {t : ℝ} (h : Names b t)
    (ht : (t : ℂ) ∈ Liouvillian) {m : ℕ} (p : Fin m → Polynomial ℂ)
    (q : Polynomial ℂ) (hq : q ≠ 0) (N : ℕ) : ∃ n : ℕ, N ≤ n ∧
      (∑ i : Fin m, (p i).eval (n : ℂ) * (b (n+i.val) : ℂ)) ≠
        q.eval (n : ℂ) * (b (n+m) : ℂ) := by
  by_contra! hh
  exact MathLab.LogCode.no_recurrence input h ht p hq (Filter.eventually_atTop.mpr ⟨N,hh⟩)

end MathLab.LogCode.Client

namespace MathLab.Outer.Client
open Complex

variable (input : OutsideQuestions.Discrepancy)
include input

public theorem equations : ∀ t a b c d P Q,
    OutsideQuestions.Equation t a b P → OutsideQuestions.Equation t c d Q →
    a = c ∧ b = d ∧ P = Q :=
  OutsideProof.unique input

public theorem family :
    AlgebraicIndependent OutsideQuestions.L (fun i : OutsideQuestions.Solutions × Bool =>
      if i.2 then i.1.val else exp i.1.val) :=
  OutsideProof.family input

public theorem three {x : ℝ} (hx : 0 < x) (he : Real.exp x + Real.exp (x^2) = 3) :
    AlgebraicIndependent OutsideQuestions.L (fun b : Bool => if b then (x : ℂ) else exp (x : ℂ)) :=
  OutsideProof.three input x hx he

public theorem array {ι : Type} (x : ι → ℝ) (n : ι → ℕ) (c : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hn : ∀ i, 2 ≤ n i) (hc : ∀ i, 2 < c i)
    (ha : ∀ i, IsAlgebraic ℚ (c i : ℂ))
    (he : ∀ i, Real.exp (x i) + Real.exp ((x i)^(n i)) = c i) :
    AlgebraicIndependent OutsideQuestions.L (fun j : ι × Bool =>
      if j.2 then (x j.1 : ℂ) else exp (x j.1 : ℂ)) ↔
    Function.Injective (fun i => (n i,c i)) :=
  OutsideProof.array input x n c hx hn hc ha he

public theorem seed :
    ∃! x : ℝ, 0 < x ∧ Real.exp x + Real.exp (x^2) = 3 ∧
      AlgebraicIndependent OutsideQuestions.L (fun b : Bool => if b then (x : ℂ) else exp (x : ℂ)) := by
  obtain ⟨x,⟨hx,he⟩,hu⟩ := OutsideProof.existence 2 3 (le_refl _) (by norm_num)
  exact ⟨x,⟨hx,he,three input hx he⟩,fun y h => hu y ⟨h.1,h.2.1⟩⟩

end MathLab.Outer.Client

namespace MathLab.Blocks.Client

variable (input : BlocksQuestions.Discrepancy)
include input

public theorem classify : BlocksQuestions.Classification := BlocksProof.classify input
public theorem coefficients : BlocksQuestions.Coefficients := BlocksProof.coefficients input
public theorem monomials : BlocksQuestions.Monomials := BlocksProof.monomials input
public theorem unique : BlocksQuestions.Unique := BlocksProof.unique input
public theorem real : BlocksQuestions.RealTest := BlocksProof.real input
public theorem series : BlocksQuestions.Series := BlocksProof.series input
public theorem seed : BlocksQuestions.Seed := BlocksProof.seed input

end MathLab.Blocks.Client

#print axioms MathLab.ExpCycle.Client.test
#print axioms MathLab.ExpCycle.Client.relations
#print axioms MathLab.ExpCycle.Client.normalized_values
#print axioms MathLab.ExpCycle.Client.same_degree
#print axioms MathLab.ExpCycle.Client.W
#print axioms MathLab.ExpCycle.Client.cycles
#print axioms MathLab.ExpCycle.Client.real_example
#print axioms MathLab.ClosedTuples.Client.logs
#print axioms MathLab.ClosedTuples.Client.exponentials
#print axioms MathLab.ClosedTuples.Client.log_relations
#print axioms MathLab.ClosedTuples.Client.exp_relations
#print axioms MathLab.ClosedTuples.Client.recovery
#print axioms MathLab.ClosedTuples.Client.lines
#print axioms MathLab.ClosedTuples.Client.forest
#print axioms MathLab.ClosedTuples.Client.together
#print axioms MathLab.ClosedTuples.Client.heights
#print axioms MathLab.LogCode.Client.infinite_family
#print axioms MathLab.LogCode.Client.repeats
#print axioms MathLab.LogCode.Client.nonrepeating
#print axioms MathLab.LogCode.Client.two_orbit
#print axioms MathLab.LogCode.Client.many_orbits
#print axioms MathLab.LogCode.Client.paths
#print axioms MathLab.LogCode.Client.visits
#print axioms MathLab.LogCode.Client.cutoff
#print axioms MathLab.LogCode.Client.no_recurrence
#print axioms MathLab.Outer.Client.equations
#print axioms MathLab.Outer.Client.family
#print axioms MathLab.Outer.Client.three
#print axioms MathLab.Outer.Client.array
#print axioms MathLab.Outer.Client.seed
#print axioms MathLab.Blocks.Client.classify
#print axioms MathLab.Blocks.Client.coefficients
#print axioms MathLab.Blocks.Client.monomials
#print axioms MathLab.Blocks.Client.unique
#print axioms MathLab.Blocks.Client.real
#print axioms MathLab.Blocks.Client.series
#print axioms MathLab.Blocks.Client.seed
