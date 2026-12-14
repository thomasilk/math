module

public import MathLab.TwinMove
public import MathLab.TwinMeet

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- The algebraic closure in C of a subfield. -/
def close (K : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure K ℂ).restrictScalars ℚ

theorem in_close : x ∈ close K ↔ IsAlgebraic K x := mem_algebraicClosure_iff

theorem le_close (K : IntermediateField ℚ ℂ) : K ≤ close K :=
  fun _ h => in_close.mpr (member_alg h)

theorem close_full (K : IntermediateField ℚ ℂ) : Full (close K) :=
  fun _ h => in_close.mpr (drop_alg h)

theorem close_min (h : K ≤ L) (hl : Full L) : close K ≤ L :=
  fun _ hx => hl _ (extend_alg h (in_close.mp hx))

theorem generate_le (r : Rigid M K) : generated M ≤ K := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x (hx|⟨z,hz,rfl⟩)
  · exact r.inside hx
  · exact r.outputs _ hz

/-- A rigid field is algebraic over its inputs and their outputs.
Otherwise a derivation could move a transcendental point while fixing
all those data. -/
theorem field_le (r : Rigid M K) : K ≤ stage M := by
  intro a ha
  by_contra hn
  obtain ⟨d,hk,_,hm⟩ := move_in (le_top : close (generated M) ≤ ⊤)
    (close_full _) (show a ∈ (⊤ : IntermediateField ℚ ℂ) from trivial) hn
  have he := r.kill d (fun z hz => by
    rw [hk _ (inside_stage hz),hk _ (exp_stage hz),zero_div,sub_zero]) _ ha
  exact zero_ne_one (he.symm.trans hm)

theorem recover (r : Rigid M K) (hk : Full K) : K = stage M :=
  le_antisymm (field_le r) (close_min (generate_le r) hk)

/-- The field common to two constructions is obtained from precisely
the inputs common to both, together with their exponentials. -/
theorem common (r : Rigid M K) (s : Rigid N L) (hd : Discrepancy)
    (hk : Full K) (hl : Full L) : K ⊓ L = stage (M ⊓ N) :=
  recover (meet r s hd) (full_inf hk hl)

/-- Both the forward and inverse maps between the ordered collections. -/
theorem order_test (r : Rigid M K) (s : Rigid N L) (hd : Discrepancy) (hl : Full L) :
    K ≤ L ↔ M ≤ N := by
  refine ⟨fun h a ha => (s.domain hd a).mpr ⟨h (r.inside ha),h (r.outputs _ ha)⟩,?_⟩
  intro h
  exact (field_le r).trans ((stage_mono h).trans (recover s hl).ge)

end MathLab.Towers

