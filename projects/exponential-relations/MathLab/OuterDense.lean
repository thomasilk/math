module

public import MathLab.OuterArray

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


open Filter Topology

theorem below_entry {i : Address} {x : ℝ}
    (h : level (i.1+2) x < i.2.val) : x < entry i := by
  rw [← (entry_spec i).2] at h
  rcases lt_trichotomy x (entry i) with g|g|g
  · exact g
  · exact (h.ne (congrArg (level _) g)).elim
  · exact (not_lt_of_gt h (level_strict _ (entry_spec i).1.le g)).elim

theorem above_entry {i : Address} {x : ℝ} (hx : 0 ≤ x)
    (h : i.2.val < level (i.1+2) x) : entry i < x := by
  rw [← (entry_spec i).2] at h
  rcases lt_trichotomy (entry i) x with g|g|g
  · exact g
  · exact (h.ne (congrArg (level _) g)).elim
  · exact (not_lt_of_gt h (level_strict _ hx g)).elim

/-- Every positive interval contains a member in each row. -/
theorem dense (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ c : Levels, x < entry (n,c) ∧ entry (n,c) < y := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (level_strict (n+2) hx h)
  have hh : 2 < (q : ℝ) := by
    have h0 := Real.one_le_exp hx
    have h1 := Real.one_le_exp (pow_nonneg hx (n+2))
    unfold level at hq
    linarith
  let c : Levels := ⟨q,hh,by rw [Complex.ofReal_ratCast];exact rational_in _ q⟩
  exact ⟨c,below_entry hq,above_entry (hx.trans h.le) hq'⟩

def three_level : Levels := ⟨3,by norm_num,by
  rw [show ((3 : ℝ) : ℂ) = 3 by norm_num]
  exact ofNat_mem _ _⟩

def seq (n : ℕ) := entry (n,three_level)

theorem seq_spec (n : ℕ) :
    0 < seq n ∧ Real.exp (seq n) + Real.exp ((seq n)^(n+2)) = 3 :=
  entry_spec (n,three_level)

theorem seq_bounds (n : ℕ) : seq n < Real.log 2 ∧ Real.log 2 < 1 := by
  have ⟨hx,h⟩ := seq_spec n
  have hh := Real.exp_lt_exp.mpr (pow_pos hx (n+2))
  rw [Real.exp_zero] at hh
  have h2 := Real.exp_log (show (0 : ℝ) < 2 by norm_num)
  exact ⟨Real.exp_lt_exp.mp (by linarith), Real.exp_lt_exp.mp (by linarith [Real.exp_one_gt_d9])⟩

theorem seq_strict : StrictMono seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  have ⟨hx,h⟩ := seq_spec n
  have hu := (seq_bounds n).1.trans (seq_bounds n).2
  have hp : (seq n)^(n.succ+2) < (seq n)^(n+2) := by
    rw [show n.succ+2 = n+2+1 by omega,pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hx _) hu
  exact below_entry (i := (n.succ,three_level))
    ((add_lt_add_right (Real.exp_lt_exp.mpr hp) _).trans_eq h)

theorem seq_limit : Tendsto seq atTop (𝓝 (Real.log 2)) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.log_pos
    (show (1 : ℝ) < 2 by norm_num)).le (seq_bounds 0).2).comp (tendsto_add_atTop_nat 2)
  have hq : Tendsto (fun n => (seq n)^(n+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze hp (fun n => (pow_pos (seq_spec n).1 _).le)
      (fun n => pow_le_pow_left₀ (seq_spec n).1.le (seq_bounds n).1.le _)
  have hh : Tendsto (fun n => 3 - Real.exp ((seq n)^(n+2))) atTop
      (𝓝 (3 - Real.exp 0)) := tendsto_const_nhds.sub hq.rexp
  rw [Real.exp_zero, show (3:ℝ)-1=2 by norm_num] at hh
  have ht := hh.log (by norm_num)
  have e : (fun n => Real.log (3 - Real.exp ((seq n)^(n+2)))) = seq := by
    funext n
    rw [← (seq_spec n).2,add_sub_cancel_right,Real.log_exp]
  rwa [e] at ht

end MathLab.Outer

