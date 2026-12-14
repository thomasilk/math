module

public import MathLab.CodeContraction

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {ι : Type} {p : ι → ι} {a : ι → ℕ} {i : ι}

/-- The orbit of each state is finite. Different states may have different
periods and different transient lengths. -/
def FiniteOrbits (p : ι → ι) : Prop :=
  ∀ i, (Set.range (fun n : ℕ => p^[n] i)).Finite

/-- Labels encountered along a path. -/
def digits (p : ι → ι) (a : ι → ℕ) (i : ι) (n : ℕ) : ℕ := a (p^[n] i)

/-- A finite-valued sequence satisfying the logarithmic recursion. -/
def Reads (b : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  (Set.range x).Finite ∧ ∀ n, x n = letter (b n) (x (n+1))

theorem Reads.unique {b : ℕ → ℕ} {x y : ℕ → ℝ} (hx : Reads b x) (hy : Reads b y) :
    x = y := by
  let d (q : ℝ × ℝ) := dist q.1 q.2
  have hf : (Set.range fun n => d (x n,y n)).Finite := by
    refine ((hx.1.prod hy.1).image d).subset ?_
    rintro _ ⟨n,rfl⟩
    exact ⟨(x n,y n),⟨Set.mem_range_self _,Set.mem_range_self _⟩,rfl⟩
  obtain ⟨t,⟨n,rfl⟩,hm⟩ := hf.exists_maximal (Set.range_nonempty _)
  have he (k : ℕ) : dist (x k) (y k) ≤ dist (x n) (y n) :=
    le_of_not_gt fun h => h.not_ge (hm (Set.mem_range_self k) h.le)
  have h : dist (x n) (y n) ≤ (1/2) * dist (x (n+1)) (y (n+1)) := by
    rw [hx.2 n,hy.2 n]
    exact letter_dist _ _ _
  have hn := he (n+1)
  funext k
  exact dist_le_zero.mp (by linarith [he k])

theorem read_exists (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) :
    ∃ x, Reads (digits p a i) x := by
  let O := Set.range (fun n : ℕ => p^[n] i)
  let _ : Finite O := hp i
  have h (u : O) : p u.val ∈ O := by
    obtain ⟨n,hn⟩ := u.property
    exact ⟨n+1,(Function.iterate_succ_apply' p n i).trans (congrArg p hn)⟩
  let f (u : O) : O := ⟨p u,h u⟩
  let e (n : ℕ) : O := ⟨p^[n] i,Set.mem_range_self n⟩
  obtain ⟨z,hz,_⟩ := unique_finite f (fun u => a u)
  have he (n : ℕ) : f (e n) = e (n+1) :=
    Subtype.ext (Function.iterate_succ_apply' p n i).symm
  refine ⟨z ∘ e, (Set.finite_range z).subset (Set.range_comp_subset_range _ _), ?_⟩
  intro n
  have hh : z (e n) = letter (a (e n)) (z (f (e n))) := congrFun hz.symm (e n)
  rw [he] at hh
  exact hh

end MathLab.LogCode

