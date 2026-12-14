import MathLab.DelayExact
import MathLab.DelayWitness

/-! The equality example still has an explicit invariant subspace for the unperturbed operator. Its kernel is nonzero and proper. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem native (d : ℕ) :
    ∃ M : Submodule ℂ Seqs, middle M ∧ stable (device d) M := by
  let T := device d
  let K := T.toLinearMap.ker
  have he : spike 0 ∈ K := killed (d+1) 1
  refine ⟨K,⟨K.ne_bot_iff.mpr ⟨spike 0,he,spike_ne 0⟩,?_,T.isClosed_ker⟩,?_⟩
  · intro ht
    have hu : spike 1 ∈ K := by rw [ht]; exact Submodule.mem_top
    have hv : shift (d+1) 1 (spike 1) = 0 := hu
    have hh := DFunLike.congr_fun hv 0
    rw [shift_apply, spike_apply, ite_eq_left (by decide), mul_one] at hh
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (heights_pos _ _ _).ne'
      (heights_pos _ _ _).ne') hh
  · intro y hy
    rw [show device d y = 0 from hy]
    exact K.zero_mem

end MathLab.Delay
