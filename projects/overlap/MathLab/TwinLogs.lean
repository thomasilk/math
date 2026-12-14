module

public import MathLab.TwinHeights
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- Rational span of all logarithms of nonzero elements of K.
For a relatively algebraically closed K the set is already a space. -/
def inputs (K : IntermediateField ℚ ℂ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (exp ⁻¹' (K : Set ℂ))

theorem input_of (h : exp x ∈ K) : x ∈ inputs K :=
  Submodule.subset_span h

theorem output_of (hk : Full K) (h : x ∈ inputs K) : exp x ∈ K := by
  induction h using Submodule.span_induction with
  | mem a ha => exact ha
  | zero => rw [exp_zero]; exact one_mem _
  | add a b _ _ ha hb => rw [exp_add]; exact mul_mem ha hb
  | smul q a _ ha =>
    apply hk
    apply IsAlgebraic.of_pow q.den_pos
    have hu : (q.den : ℂ) * (q : ℂ) = q.num := by exact_mod_cast q.den_mul_eq_num
    rw [← Complex.exp_nat_mul,Rat.smul_def,← mul_assoc,hu,Complex.exp_int_mul]
    exact member_alg (K.toSubfield.zpow_mem ha q.num)

theorem contains_outputs (K : IntermediateField ℚ ℂ) : K ≤ stage (inputs K) := by
  intro a ha
  by_cases h : a = 0
  · rw [h]; exact zero_mem _
  rw [← Complex.exp_log h]
  exact exp_stage (input_of (by rwa [Complex.exp_log h]))

theorem log_extend (r : Rigid M K) : Rigid (inputs K) (stage (inputs K)) := by
  apply rigid_stage
  intro d h t ht
  have hk := r.kill d (fun z hz => h z (input_of (r.outputs _ hz)))
  induction ht using Submodule.span_induction with
  | mem a ha =>
    have hh := h a (input_of ha)
    rwa [hk _ ha,zero_div,sub_zero] at hh
  | zero => exact map_zero d
  | add a b _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul q a _ ha => rw [map_rat_smul,ha,smul_zero]

/-- Logarithms with all branches and algebraic operations, starting over K. -/
def depth (K : IntermediateField ℚ ℂ) : ℕ → IntermediateField ℚ ℂ
  | 0 => K
  | n+1 => stage (inputs (depth K n))

def down (K : IntermediateField ℚ ℂ) := iSup (depth K)

theorem depth_mono (K : IntermediateField ℚ ℂ) : Monotone (depth K) :=
  monotone_nat_of_le_succ (fun n => contains_outputs (depth K n))

theorem depth_full (hk : Full K) : ∀ n, Full (depth K n)
  | 0 => hk
  | _+1 => fun _ h => stage_closed h

theorem depth_rigid (r : Rigid M K) (n : ℕ) :
    Rigid (inputs (depth K n)) (depth K (n+1)) := by
  induction n with
  | zero => exact log_extend r
  | succ n ih => exact log_extend ih

theorem le_down (K : IntermediateField ℚ ℂ) : K ≤ down K :=
  le_iSup (depth K) 0

theorem mem_down : x ∈ down K ↔ ∃ n, x ∈ depth K n :=
  in_union (depth_mono K)

theorem down_closed (h : exp x ∈ down K) : x ∈ down K := by
  obtain ⟨n,hn⟩ := mem_down.mp h
  exact mem_down.mpr ⟨n+1,inside_stage (input_of hn)⟩

end MathLab.Towers

