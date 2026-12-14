module

public import MathLab.BlockFinite
public import MathLab.BlockAddress

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Series
variable {r : ℝ} (hr : r ≤ 1)

/-- Undo the subtraction of one per term. -/
theorem sum_exp (n : ℕ) :
    ∑ i : Fin (n+2), Real.exp (root hr n ^ (i.val+1)) =
      ((n+3 : ℕ) : ℝ) + r * root hr n := by
  have h := equation hr n
  simp only [term,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    at h
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (root hr n ^ (i+1)))]
  push_cast at h ⊢
  linarith

theorem card_alg (n : ℕ) : (((n+3 : ℕ) : ℝ) : ℂ) ∈ Numbers := by
  rw [Complex.ofReal_natCast]
  exact natCast_mem _ _

/-- An algebraic slope permits the arithmetic test as well. -/
def row (ha : (r : ℂ) ∈ Numbers) (n : ℕ) : Row (Fin (n+2)) where
  k := 0
  other := ⟨1,by simp⟩
  e i := i.val + 1
  one := rfl
  pos i := Nat.succ_pos _
  inj _ _ h := Fin.ext (Nat.add_right_cancel h)
  a _ := ((↑(n+3) : ℝ))⁻¹
  alg _ := by rw [Complex.ofReal_inv];exact Numbers.inv_mem (card_alg n)
  ha _ := by positivity
  bound := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← div_eq_mul_inv]
    apply (div_lt_one (by positivity : (0 : ℝ) < ↑(n+3))).mpr
    exact_mod_cast Nat.lt_succ_self (n+2)
  b := r / ↑(n+3)
  slope := by rw [← one_div]; exact div_le_div_of_nonneg_right hr (by positivity)
  hb := by rw [Complex.ofReal_div];exact Numbers.div_mem ha (card_alg n)

theorem row_eq (ha : (r : ℂ) ∈ Numbers) (n : ℕ) : (row hr ha n).root = root hr n := by
  apply (row hr ha n).solve.unique (row hr ha n).spec
  refine ⟨(spec hr n).1,?_⟩
  change (∑ i : Fin (n+2), (↑(n+3) : ℝ)⁻¹ * Real.exp (root hr n ^ (i.val+1))) -
    r / ↑(n+3) * root hr n = 1
  rw [← Finset.mul_sum,sum_exp]
  have h0 : (↑(n+3) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem identify (hd : Discrepancy) {s : ℝ} (hs : s ≤ 1) (ha : (r : ℂ) ∈ Numbers)
    (hb : (s : ℂ) ∈ Numbers) {m n : ℕ} (h : root hr m = root hs n) :
    m = n ∧ r = s := by
  have he : (row hr ha m).root = (row hs hb n).root := by rw [row_eq,row_eq,h]
  obtain ⟨σ,_⟩ := (row hr ha m).data.uniqueness (row hs hb n).data hd (congrArg Complex.ofReal he)
  have hm := Fintype.card_congr σ
  rw [Fintype.card_fin,Fintype.card_fin] at hm
  have hm' := Nat.add_right_cancel hm
  subst n
  have hu := equation hs m
  rw [← h,equation] at hu
  exact ⟨rfl,mul_right_cancel₀ (spec hr m).1.ne' (add_left_cancel hu)⟩

end Series

end MathLab.Blocks

