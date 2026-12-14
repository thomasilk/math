module

public import MathLab.TwinReverse

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


theorem inputs_mono (h : K ≤ L) : inputs K ≤ inputs L :=
  Submodule.span_mono (fun _ hx => h hx)

theorem input_finite (h : x ∈ inputs (down K)) : ∃ n, x ∈ inputs (depth K n) := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨n,hn⟩ := mem_down.mp (show exp a ∈ down K from ha)
    exact ⟨n,input_of hn⟩
  | zero => exact ⟨0,zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨n,hn⟩ := ha
    obtain ⟨m,hm⟩ := hb
    exact ⟨max n m,add_mem
      (inputs_mono (depth_mono K (le_max_left _ _)) hn)
      (inputs_mono (depth_mono K (le_max_right _ _)) hm)⟩
  | smul q a _ ha =>
    obtain ⟨n,hn⟩ := ha
    exact ⟨n,Submodule.smul_mem _ q hn⟩

theorem down_rigid (r : Rigid M K) (hk : Full K) :
    Rigid (inputs (down K)) (down K) := by
  have e (a : ℂ) (h : a ∈ inputs (down K)) : exp a ∈ down K := by
    obtain ⟨n,hn⟩ := input_finite h
    exact mem_down.mpr ⟨n,output_of (depth_full hk n) hn⟩
  refine ⟨fun a ha => down_closed (e _ ha),e,?_⟩
  intro d h a ha
  obtain ⟨n,hn⟩ := mem_down.mp ha
  exact (depth_rigid r n).kill d
    (fun b hb => h b (inputs_mono (le_iSup (depth K) n) hb)) _
    (depth_mono K (Nat.le_succ n) hn)

/-- Crossing from either tower to the other through the exponential
is possible exactly at the initial input space. -/
theorem crossing (r : Rigid M K) (hd : Discrepancy) (hk : Full K) (x : ℂ) :
    x ∈ up K ∧ exp x ∈ down K ↔ x ∈ M := by
  refine ⟨fun ⟨hu,he⟩ => ?_, fun hx => ⟨le_up K (r.inside hx),le_down K (r.outputs x hx)⟩⟩
  obtain ⟨n,hn⟩ := mem_down.mp he
  induction n with
  | zero =>
    obtain ⟨m,hm⟩ := mem_up.mp hu
    exact descend r hd hm hn
  | succ n ih =>
    have hle : K ≤ depth K (n+1) := depth_mono K (Nat.zero_le _)
    obtain ⟨m,hm⟩ := mem_up.mp (up_mono hle hu)
    exact ih (output_of (depth_full hk n) (descend (depth_rigid r n) hd hm hn))

/-- The upward exponential test survives extension of the base by the
whole downward tower. -/
theorem exp_over_logs (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (h : ∀ i, u i ∈ up K) :
    AlgebraicIndependent (down K) (exp ∘ u) ↔ IndependentMod M u := by
  refine ⟨fun hi => (products_of_independent hi).independent
    (fun a ha => le_down K (r.outputs _ ha)),fun hi => ?_⟩
  have rd := down_rigid r hk
  apply (pure_exp rd hd (fun i => up_mono (le_down K) (h i))).mpr
  rw [independentMod_iff]
  intro T m hm
  apply independentMod_iff.mp hi T m
  exact (crossing r hd hk _).mp
    ⟨sum_mem (fun i _ => by rw [zsmul_eq_mul]; exact mul_mem (intCast_mem _ _) (h i)),rd.outputs _ hm⟩

end MathLab.Towers

