module

public import MathLab.CodeStreams

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {ι : Type} {p : ι → ι} {a : ι → ℕ} {x : ι → ℝ} {i j : ι}

theorem Reads.next {y : ℕ → ℝ} (h : Reads (digits p a i) y) :
    Reads (digits p a (p i)) (fun n => y (n+1)) := by
  refine ⟨h.1.subset ?_,fun n => ?_⟩
  · rintro _ ⟨k,rfl⟩
    exact Set.mem_range_self _
  · rw [show digits p a (p i) n = digits p a i (n+1) by
      unfold digits; rw [Function.iterate_succ_apply]]
    exact h.2 _

/-- The value of the infinite label sequence starting at i. -/
def value (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) : ℝ := (read_exists hp a i).choose 0

theorem fixed_value (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) :
    value hp a i = letter (a i) (value hp a (p i)) := by
  have h := (read_exists hp a i).choose_spec
  unfold value
  have e := (read_exists hp a (p i)).choose_spec.unique h.next
  rw [e]
  exact h.2 0

theorem value_pos (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) : 0 < value hp a i := by
  rw [fixed_value hp a i]
  exact letter_pos _ _

theorem value_exp (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) :
    Real.exp (value hp a i) = value hp a (p i) + (a i + 2 : ℝ) := by
  have h := value_pos hp a (p i)
  rw [fixed_value hp a i,letter,max_eq_left h.le,Real.exp_log (by positivity)]

theorem reads_of_fixed (hp : FiniteOrbits p) (i : ι) (h : IsFixedPt (systemMap p a) x) :
    Reads (digits p a i) (fun n => x (p^[n] i)) := by
  refine ⟨((hp i).image x).subset ?_,fun n => ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨_,Set.mem_range_self n,rfl⟩
  · change x (p^[n] i) = letter _ (x (p^[n+1] i))
    rw [iterate_succ_apply']
    exact congrFun h.symm _

theorem unique_value (hp : FiniteOrbits p) (a : ι → ℕ) :
    ∃! x : ι → ℝ, ∀ i, 0 < x i ∧ Real.exp (x i) = x (p i) + (a i + 2 : ℝ) := by
  refine ⟨value hp a,fun i => ⟨value_pos hp a i,value_exp hp a i⟩,fun y hy => ?_⟩
  have h : IsFixedPt (systemMap p a) y := by
    funext j
    rw [systemMap, letter,max_eq_left (hy _).1.le,← (hy _).2,Real.log_exp]
  funext i
  exact congrFun ((reads_of_fixed hp i h).unique (read_exists hp a i).choose_spec) 0

theorem value_congr (hp : FiniteOrbits p) (h : digits p a i = digits p a j) :
    value hp a i = value hp a j := by
  have hh := (read_exists hp a i).choose_spec
  have hh' := Eq.mp (congrArg (fun b => Reads b (read_exists hp a i).choose) h) hh
  exact congrFun (hh'.unique (read_exists hp a j).choose_spec) 0

end MathLab.LogCode

