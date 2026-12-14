module

public import MathLab.RecoverTotals

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ} {y : K} {m : ℕ}

theorem mass_eq (s : Finset K) (W : Reports K I) (h : covers r m) :
    (load s W + offset r m) + (load s (tests W) + offset (-r) m) =
      width s m * Fintype.card I := by
  rw [add_add_add_comm,load_pair,offset_pair h,width,← add_mul]

/-- Conservation of total dimension, including the optional coordinate offsets. -/
theorem conservation (h : covers r m) (s : Finset K) (y : K) (W : Reports K I) :
    total s W r y m = load s W + offset r m := by
  have h₁ := total_lower h s y W
  have h₂ := total_lower h.neg s y (tests W)
  have h₃ := total_upper s W r y m
  rw [← mass_eq s W h] at h₃
  omega

theorem no_shift (s : Finset K) (y : K) (W : Reports K I) :
    ∑ i ∈ range s.card, finrank K (fiber s W 0 y i) = ∑ x ∈ s, finrank K (W x) := by
  have h := conservation (r := 0) (m := 0) (by intro i; simp) s y W
  simp [total,load,width,offset] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (fun z : ℤ => finrank K (fiber s W 0 y z)) (show (i:ℤ) = i - (↑(0:ℕ):ℤ) by omega)

theorem at_level (h : covers r m) (s : Finset K) (y : K) (W : Reports K I) (j : ℕ) (hj : j < width s m) :
    finrank K (fiber s W r y (j-m)) +
      finrank K (fiber s (tests W) (-r) y ((s.card:ℤ)-1-(j-m))) = Fintype.card I := by
  have he : total s W r y m + total s (tests W) (-r) y m = width s m * Fintype.card I := by
    rw [conservation h s y, conservation h.neg s y, mass_eq s W h]
  rw [← reverse_total s (tests W),total,← sum_add_distrib] at he
  have hsum : width s m * Fintype.card I = ∑ _j ∈ range (width s m), Fintype.card I := by simp
  rw [hsum] at he
  apply (sum_eq_sum_iff_of_le ?_).mp he j (mem_range.mpr hj)
  exact fun _ _ => joint_rank (by omega)

omit [Field K] in
theorem expand (s : Finset K) (r : I → ℤ) (d : ℤ) :
    ∃ m j, covers r m ∧ j < width s m ∧ (j:ℤ)-m = d := by
  let m := d.natAbs + 1 + ∑ i, (r i).natAbs
  have hd : d.natAbs < m := by unfold m; omega
  refine ⟨m,(d+m).toNat,?_,?_,by omega⟩
  · intro i
    have hh : (r i).natAbs ≤ ∑ j, (r j).natAbs := single_le_sum (f := fun j => (r j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold m
    omega
  · unfold width
    omega

/-- Exact dual window. This also covers negative shifts and an empty sample set. -/
theorem dual (s : Finset K) (y : K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    fiber s (tests W) (-r) y ((s.card:ℤ)-1-d) = perp (fiber s W r y d) := by
  refine Submodule.eq_of_le_of_finrank_eq (fiber_sound (by omega)) ?_
  obtain ⟨m,j,hm,hj,rfl⟩ := expand s r d
  exact Nat.add_left_cancel ((at_level hm s y W j hj).trans (perp_dim _).symm)

end MathLab.Recovery


