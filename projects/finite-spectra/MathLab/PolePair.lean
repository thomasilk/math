import MathLab.PoleForward
import MathLab.PoleReplacement

/-! One operator acts on two copies of complex ℓ². A single scalar connects the left sequence to the right sequence. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay

def pair (u v : Seq) : Pair := WithLp.toLp 2 (u,v)

theorem pair_ext {u v : Pair} (h : u.fst = v.fst) (h' : u.snd = v.snd) : u = v :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Seq Seq).injective (Prod.ext h h')

def join : Pair ≃L[ℂ] Seq × Seq := WithLp.prodContinuousLinearEquiv _ _ _ _

def both : Pair →L[ℂ] Pair :=
  join.symm.toContinuousLinearMap.comp ((left.prodMap right).comp join.toContinuousLinearMap)

def sensor : Pair →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0).comp
    ((ContinuousLinearMap.fst ℂ Seq Seq).comp join.toContinuousLinearMap)

@[simp] theorem pairL (u v : Seq) : (pair u v).fst = u := rfl
@[simp] theorem pairR (u v : Seq) : (pair u v).snd = v := rfl
@[simp] theorem dimL (u : Pair) : (both u).fst = left u.fst := rfl
@[simp] theorem dimR (u : Pair) : (both u).snd = right u.snd := rfl
@[simp] theorem sensor_eq (u : Pair) : sensor u = u.fst 0 := rfl

theorem sensor_ne : sensor ≠ 0 := by
  intro h
  have hh : sensor (pair (unit 0) 0) = 0 := DFunLike.congr_fun h _
  simp at hh

theorem both_L (n : ℕ) (u : Pair) : ((both^n) u).fst = (left^n) u.fst := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ' left,mul_apply_eq_comp,mul_apply_eq_comp,dimL,ih]

theorem both_R (n : ℕ) (u : Pair) : ((both^n) u).snd = (right^n) u.snd := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ' right,mul_apply_eq_comp,mul_apply_eq_comp,dimR,ih]

theorem both_norm (n : ℕ) : ‖both^n‖ ≤ (n.factorial:ℝ)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),WithLp.prod_norm_sq_eq_of_L2,
    mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add,both_L,both_R,← mul_pow,← mul_pow]
  apply add_le_add
  · gcongr
    exact ((left^n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (left_norm n) (norm_nonneg _))
  · gcongr
    exact ((right^n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (right_norm n) (norm_nonneg _))

theorem both_quasi : Quasi both := by
  have h := lowerRate.finite_quasi ((rate_upper 0).trans_lt ENNReal.ofReal_lt_top).ne
  unfold Quasi at h ⊢
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  rw [block_norm]
  exact Real.rpow_le_rpow (norm_nonneg _) (both_norm n) (by positivity)

/-- The connecting vector b may be any vector of the second copy. -/
def wire (b : Seq) := add both sensor (pair 0 b)

@[simp] theorem wire_L (b : Seq) (v : Pair) : (wire b v).fst = left v.fst := by
  simp [wire]

theorem wire_R (b : Seq) (v : Pair) :
    (wire b v).snd = right v.snd + sensor v • b := rfl

theorem wire_quasi (b : Seq) : Quasi (wire b) := by
  apply both_quasi.add_of_zero
  have hh (n : ℕ) : sensor ((both^n) (pair 0 b)) = 0 := by rw [sensor_eq,both_L,pairL,map_zero];rfl
  intro z
  rw [response,silent both_quasi hh,mul_zero]

end MathLab.Pole
