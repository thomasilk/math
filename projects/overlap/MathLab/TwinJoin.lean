module

public import MathLab.TwinRecover

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


theorem joint_rigid (r : Rigid M K) (s : Rigid N L) :
    Rigid (M ⊔ N) (stage (M ⊔ N)) := by
  apply rigid_stage
  intro d h x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  have hd := r.kill d (fun z hz => h z (show z ∈ M ⊔ N from (le_sup_left : M ≤ M ⊔ N) hz))
  have he := s.kill d (fun z hz => h z (show z ∈ M ⊔ N from (le_sup_right : N ≤ M ⊔ N) hz))
  rw [map_add,hd _ (r.inside ha),he _ (s.inside hb),zero_add]

/-- To join two fields and then close algebraically, just add the input
spaces. -/
theorem joint (r : Rigid M K) (s : Rigid N L) :
    close (K ⊔ L) = stage (M ⊔ N) := by
  apply le_antisymm
  · exact close_min (sup_le ((field_le r).trans (stage_mono le_sup_left))
      ((field_le s).trans (stage_mono le_sup_right))) (fun _ h => stage_closed h)
  · apply close_min _ (close_full _)
    apply IntermediateField.adjoin_le_iff.mpr
    have hK := le_trans (le_sup_left : K ≤ K ⊔ L) (le_close _)
    have hL := le_trans (le_sup_right : L ≤ K ⊔ L) (le_close _)
    rintro x (hx|⟨z,hz,rfl⟩)
    · obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
      exact add_mem (hK (r.inside ha)) (hL (s.inside hb))
    · obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
      rw [exp_add]
      exact mul_mem (hK (r.outputs _ ha)) (hL (s.outputs _ hb))

theorem join_pair (r : Rigid M K) (s : Rigid N L) :
    Rigid (M ⊔ N) (close (K ⊔ L)) := by
  rw [joint r s]
  exact joint_rigid r s

/-- The modular law for these fields. The join includes relative
algebraic closure, while the meet is set-theoretic intersection. -/
theorem modular {P : Submodule ℚ ℂ} {B : IntermediateField ℚ ℂ}
    (r : Rigid M K) (s : Rigid N L) (t : Rigid P B)
    (hd : Discrepancy) (hb : Full B) (h : K ≤ B) :
    close (K ⊔ L ⊓ B) = close (K ⊔ L) ⊓ B := by
  rw [joint r (meet s t hd),common (join_pair r s) t hd (close_full _) hb,
    sup_inf_assoc_of_le N ((order_test r t hd hb).mp h)]

end MathLab.Towers

