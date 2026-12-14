module

public import MathLab.RecoverHeight

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

/-- For one new constraint, only the previously attainable values matter. -/
theorem one_condition (B : Submodule K (Curve K I)) [FiniteDimensional K B] (y : K)
    (V : Space K I) :
    missing (B.map (atPoint y)) V + finrank K (B ⊓ V.comap (atPoint y) : Submodule K (Curve K I)) =
      finrank K B := by
  have hv := restriction_rank (B.map (atPoint y)) V.mkQ
  rw [Submodule.ker_mkQ] at hv
  have hh := restriction_rank B (V.mkQ.comp (atPoint y))
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at hh
  rw [Submodule.map_comp] at hh
  have hr := restore (B.map (atPoint y)) V
  omega

namespace Motion

variable (A : Motion K I) {s t : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ} {a : K}

omit [Fintype I] in
theorem grow_sample (a : K) (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    A.joint (insert a s) W r d = (A.joint s W r d) ⊓ (W a).comap (atPoint a) := by
  ext f
  simp only [joint,Submodule.mem_inf,mem_fits,mem_insert,Submodule.mem_comap]
  grind

theorem charge (a : K) (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    missing (A.read s W r a d) (W a) + finrank K (A.joint (insert a s) W r d) =
      finrank K (A.joint s W r d) := by
  rw [A.grow_sample]
  exact one_condition _ _ _

omit [Fintype I] in
theorem blank (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    A.joint ∅ W r d = A.parts r d := by
  ext f
  simp [joint,A.mem_parts,mem_fits]

theorem outlay (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    finrank K (A.parts r d) ≤ finrank K (A.joint s W r d) + A.errors s W := by
  unfold errors
  induction s using Finset.induction_on with
  | empty => rw [A.blank,sum_empty,add_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have h := A.charge a s W r d
    have hl := missing_mono (W a) (A.read_le (y := a) (r := r) (s := s) (W := W) (d := d))
    omega

theorem full_charge (h : ∀ a ∈ s, A.plane a ≤ A.read (s.erase a) W r a d) :
    finrank K (A.parts r d) = finrank K (A.joint s W r d) + A.errors s W := by
  unfold errors
  induction s using Finset.induction_on with
  | empty => rw [A.blank,sum_empty,add_zero]
  | @insert a s ha ih =>
    have ha' := h a (mem_insert_self _ _)
    rw [erase_insert ha] at ha'
    have hc := A.charge a s W r d
    rw [le_antisymm A.read_le ha'] at hc
    have hh := ih (fun b hb => (h b (mem_insert_of_mem hb)).trans (Submodule.map_mono
      (A.shrink (erase_subset_erase _ (subset_insert a s)) le_rfl)))
    rw [sum_insert ha]
    omega

theorem saving (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    (A.rank:ℤ) * (d+1) - finrank K (A.joint s W r d) ≤ A.price s W r := by
  have hi := A.lower r d
  have hc := A.outlay s W r d
  unfold deficit at hi
  unfold price
  omega

end Motion

end MathLab.Recovery

