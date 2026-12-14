module

public import MathLab.BlockCoefficients
public import MathLab.CycleExample

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


/-- A weighted sum of exponentials of positive powers on the left,
and an affine function with intercept one on the right. -/
structure Row (I : Type) [Fintype I] where
  k : I
  other : ∃ i, i ≠ k
  e : I → ℕ
  pos : ∀ i, 0 < e i
  one : e k = 1
  inj : Function.Injective e
  a : I → ℝ
  alg : ∀ i, (a i : ℂ) ∈ Numbers
  ha : ∀ i, 0 < a i
  bound : ∑ i, a i < 1
  b : ℝ
  slope : b ≤ a k
  hb : (b : ℂ) ∈ Numbers

namespace Row
variable (p : Row I)

def term (x : ℝ) (i : I) := p.a i * Real.exp (x ^ p.e i)
def f (x : ℝ) := (∑ i, p.term x i) - p.b * x

theorem rise {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    y - x < Real.exp y - Real.exp x := by
  have h0 : (y - x + 1) * Real.exp x < Real.exp y := by
    have he := Real.add_one_lt_exp (sub_pos.mpr h).ne'
    rw [Real.exp_sub] at he
    exact (lt_div_iff₀ (Real.exp_pos x)).mp he
  have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp hx) (sub_nonneg.mpr h.le)
  linarith

theorem inc {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : p.f x < p.f y := by
  have h1 : p.b * (y-x) < p.term y p.k - p.term x p.k := by
    rw [term,term,p.one,pow_one,pow_one,← mul_sub]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right p.slope (sub_nonneg.mpr h.le))
      (mul_lt_mul_of_pos_left (rise hx h) (p.ha _))
  have h2 : p.b * (y-x) < (∑ i, p.term y i) - ∑ i, p.term x i := by
    rw [← Finset.sum_sub_distrib]
    apply lt_of_lt_of_le h1
    apply Finset.single_le_sum (f := fun i => p.term y i - p.term x i) _ (Finset.mem_univ p.k)
    intro i _
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ hx h.le _)) (p.ha i).le)
  unfold f
  linarith

theorem upper : ∃ y : ℝ, 0 < y ∧ 1 < p.f y := by
  obtain ⟨i,hi⟩ := p.other
  let y := max 1 (p.a i)⁻¹
  have h1 : 1 ≤ y := le_max_left _ _
  have hy := zero_lt_one.trans_le h1
  have hk : p.b * y < p.term y p.k := by
    rw [term,p.one,pow_one]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right p.slope hy.le)
      (mul_lt_mul_of_pos_left (by linarith [Real.add_one_le_exp y]) (p.ha p.k))
  have hu : 1 < p.term y i := by
    have hv : (p.a i)⁻¹ < Real.exp (y ^ p.e i) := by
      apply lt_of_le_of_lt (le_max_right (1 : ℝ) _)
      apply lt_of_le_of_lt (le_self_pow₀ h1 (p.pos i).ne')
      linarith [Real.add_one_le_exp (y^p.e i)]
    exact (mul_inv_cancel₀ (p.ha i).ne').symm.trans_lt (mul_lt_mul_of_pos_left hv (p.ha i))
  have hr : 1 < ∑ j ∈ Finset.univ.erase p.k, p.term y j :=
    hu.trans_le (Finset.single_le_sum (f := p.term y)
      (fun j _ => (mul_pos (p.ha j) (Real.exp_pos _)).le)
      (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩))
  refine ⟨y,hy,?_⟩
  rw [f,← Finset.add_sum_erase _ _ (Finset.mem_univ p.k)]
  linarith

/-- The affine level has exactly one strictly positive preimage. -/
theorem solve : ∃! x : ℝ, 0 < x ∧ p.f x = 1 := by
  obtain ⟨b,h0,hr⟩ := p.upper
  have ht : Continuous p.f := by unfold f term; fun_prop
  have hl : p.f 0 < 1 := by
    rw [f,mul_zero,sub_zero]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ => ?_) p.bound
    rw [term,zero_pow (p.pos i).ne',Real.exp_zero,mul_one]
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo h0.le ht.continuousOn
    (show (1 : ℝ) ∈ Set.Ioo (p.f 0) (p.f b) from ⟨hl,hr⟩)
  refine ⟨x,⟨hx.1,he⟩,fun y ⟨hy,h⟩ => ?_⟩
  rcases lt_trichotomy y x with g|g|g
  · exact ((p.inc hy.le g).ne (h.trans he.symm)).elim
  · exact g
  · exact ((p.inc hx.1.le g).ne (he.trans h.symm)).elim

def root := p.solve.exists.choose
theorem spec : 0 < p.root ∧ p.f p.root = 1 := p.solve.exists.choose_spec

end Row

end MathLab.Blocks

