module

public import MathLab.DepthLength
public import MathLab.CodeInfinite
public import MathLab.CodeContinuum
public import MathLab.CodePrediction

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function Complex ElPaths Polynomial
variable {b : ℕ → ℕ} {x : ℕ → ℝ} {t : ℝ} {n : ℕ}

def embed (x : ℕ → ℝ) (i : ℕ) : ℂ := x i

theorem Fits.edges (h : Fits b x) (i : ℕ) : Edge (embed x i) (embed x (i+1)) := by
  refine Edge.of_poly (p := Polynomial.X + C (b i + 2 : Numbers))
    (ofReal_ne_zero.mpr (h.pos _).ne') (ofReal_ne_zero.mpr (h.pos _).ne')
    (by rw [natDegree_X_add_C]; exact one_ne_zero) ?_
  unfold embed
  rw [← ofReal_exp,h.exp,map_add,aeval_X,aeval_C,ofReal_add,ofReal_add,ofReal_ofNat,ofReal_natCast]
  rfl

theorem Fits.elementary (h : Fits b x) (h0 : (x 0 : ℂ) ∈ Liouvillian) :
    ElPaths.Path (embed x) Set.univ := path_of_edges h.edges h0

theorem Fits.one_alg (h : Fits b x) (hd : Discrepancy) (h0 : (x 0 : ℂ) ∈ Liouvillian)
    {i j : ℕ} (hi : (x i : ℂ) ∈ Numbers) (hj : (x j : ℂ) ∈ Numbers) : i = j :=
  (h.elementary h0).at_most_one hd trivial trivial hi hj

theorem Fits.independent (h : Fits b x) (hd : Discrepancy) (h0 : (x 0 : ℂ) ∈ Liouvillian) :
    AlgebraicIndependent Numbers (fun i : {i : ℕ // (x i : ℂ) ∉ Numbers} => (x i.val : ℂ)) := by
  let f (i : {i : ℕ // (x i : ℂ) ∉ Numbers}) :
      {j : ℕ // j ∈ (Set.univ : Set ℕ) ∧ embed x j ∉ Numbers} := ⟨i.val,trivial,i.property⟩
  have hh := ((h.elementary h0).independent hd).comp f
    (fun _ _ he => by
      have hm := congrArg Subtype.val he
      exact Subtype.ext hm)
  simpa only [Function.comp_def,embed,f] using hh

theorem Fits.after (h : Fits b x) (hd : Discrepancy) (h0 : (x 0 : ℂ) ∈ rounds n) :
    AlgebraicIndependent (rounds n) (fun k : ℕ => (x (2*n+1+k) : ℂ)) := by
  simpa only [embed] using (rounds_tail (n := n) (z := embed x) hd h.edges h0)

theorem Fits.from_alg (h : Fits b x) (hd : Discrepancy) (h0 : (x 0 : ℂ) ∈ Numbers) :
    AlgebraicIndependent Numbers (fun k : ℕ => (x (k+1) : ℂ)) := by
  have hh := tail hd h.edges (n := 0) h0
  rw [base_stair] at hh
  simpa only [zero_add,add_comm 1,embed] using hh

def orbit (t : ℝ) (n : ℕ) : ℝ := rest^[n] t

theorem fits_greedy (ht : seed ≤ t) : Fits (greedy t) (orbit t) := by
  refine ⟨⟨max t (seed+1),?_⟩,?_⟩
  · rintro (_|n)
    · exact le_max_left _ _
    · rw [orbit,iterate_succ_apply']
      exact (step (in_range ht n)).2.le.trans (le_max_right _ _)
  · intro n
    rw [orbit,orbit,iterate_succ_apply']
    exact (parse (in_range ht n)).symm

/-- Bounded orbit of the integer two. -/
theorem two (hd : Discrepancy) :
    AlgebraicIndependent Numbers (fun n : ℕ => (orbit 2 (n+1) : ℂ)) := by
  apply (fits_greedy (t := 2) (by linarith [seed_bounds.2])).from_alg hd
  change ((2:ℝ):ℂ) ∈ Numbers
  rw [ofReal_ofNat]
  exact ofNat_mem Numbers 2

end MathLab.LogCode

