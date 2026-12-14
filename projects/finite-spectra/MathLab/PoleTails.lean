import MathLab.PoleEndpoint
import MathLab.PoleSubspaces

/-! The subspace starting at coordinate j consists of functionals vanishing on the first j spikes. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

def tailSpace (j : ℕ) : Submodule ℂ Dual where
  carrier := {v | ∀ i < j, v (spike i) = 0}
  add_mem' := fun {u v} hu hv i hi => by rw [add_apply,hu i hi,hv i hi,zero_add]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a v hv i hi => by rw [smul_apply,hv i hi,smul_zero]

theorem tail_iff (j : ℕ) (v : Dual) : v ∈ tailSpace j ↔ ∀ i < j, v (spike i) = 0 := Iff.rfl

theorem tail_point (j i : ℕ) : point i ∈ tailSpace j ↔ j ≤ i := by
  rw [tail_iff]
  constructor
  · intro h
    by_contra! hi
    have hh := h i hi
    simp [point_apply,spike_apply] at hh
  intro hi n hn
  simp [point_apply,spike_apply,(hn.trans_le hi).ne']

theorem tail_order (j i : ℕ) : tailSpace i ≤ tailSpace j ↔ j ≤ i := by
  refine ⟨fun h => (tail_point j i).mp (h ((tail_point i i).mpr le_rfl)),?_⟩
  exact fun h _ hv n hn => hv n (hn.trans_le h)

theorem tail_unique : Function.Injective tailSpace :=
  fun _ _ he => le_antisymm ((tail_order _ _).mp he.ge) ((tail_order _ _).mp he.le)

theorem tail_closed (j : ℕ) : IsClosed (tailSpace j : Set Dual) := by
  have he : (tailSpace j : Set Dual) = ⋂ i : ℕ, ⋂ _ : i < j,
      {v : Dual | measureAt (spike i) v = 0} := by
    ext v
    simp only [SetLike.mem_coe,tail_iff,mem_iInter,mem_ofPred_eq,measureAt_apply]
  rw [he]
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
    isClosed_eq (measureAt (spike i)).continuous continuous_const))

theorem tail_ne (j : ℕ) : tailSpace j ≠ ⊥ :=
  (tailSpace j).ne_bot_iff.mpr ⟨point j,(tail_point j j).mpr le_rfl,point_ne j⟩

theorem tail_all : tailSpace 0 = ⊤ := by
  apply top_unique
  intro v _
  exact fun i hi => (Nat.not_lt_zero i hi).elim

theorem tail_proper (j : ℕ) : tailSpace j ≠ ⊤ ↔ 0 < j := by
  rw [←tail_all,Ne,tail_unique.eq_iff,Nat.pos_iff_ne_zero]

theorem first_read (d k : ℕ) (v : Dual) : forward d k v (spike 0) = 0 := by
  have he : prefixShift d k (spike 0) = 0 := by
    apply ZeroAtInftyContinuousMap.ext
    intro i
    rw [prefix_apply,spike_apply,ite_eq_right (Nat.succ_ne_zero i),mul_zero]
    rfl
  rw [forward_apply,he,map_zero]

theorem later_read (d k : ℕ) (v : Dual) (i : ℕ) :
    forward d k v (spike (i+1)) = stepWeight d k i * v (spike i) := by
  have he : prefixShift d k (spike (i+1)) = stepWeight d k i • spike i := by
    apply ZeroAtInftyContinuousMap.ext
    intro j
    rw [prefix_apply,ZeroAtInftyContinuousMap.smul_apply,smul_eq_mul,spike_apply,spike_apply]
    by_cases h : j = i <;> simp [h]
  rw [forward_apply,he,map_smul,smul_eq_mul]

theorem tail_step (d k : ℕ) {j : ℕ} {u : Dual} (h : u ∈ tailSpace j) :
    forward d k u ∈ tailSpace (j+1) := by
  intro i hi
  cases i with
  | zero => exact first_read d k _
  | succ i => rw [later_read,h i (by omega),mul_zero]

theorem tail_stable (d k j : ℕ) : stable (forward d k) (tailSpace j) :=
  fun _ h => (tail_order j (j+1)).mpr (Nat.le_succ j) (tail_step d k h)

end MathLab.Pole
