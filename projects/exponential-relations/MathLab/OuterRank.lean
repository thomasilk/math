module

public import MathLab.OuterPoints

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {t : ℂ} {K : IntermediateField ℚ ℂ} {P : ℂ[X]}

theorem low_bound (a b : ℂ) : (C a + C b*X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_C]
    decide
  · by_cases hb : b = 0
    · simp [hb]
    exact (natDegree_C_mul_X b hb).le

theorem high_bound (h : 2 ≤ P.natDegree) (a b c : ℂ) :
    (C a + C b*X + C c*P).natDegree ≤ P.natDegree := by
  refine (natDegree_add_le _ _).trans (max_le ((low_bound _ _).trans (by omega)) ?_)
  by_cases hc : c = 0
  · simp [hc]
  exact (natDegree_C_mul hc).le

theorem high_degree (h : 2 ≤ P.natDegree) (a b : ℂ) {c : ℂ} (hc : c ≠ 0) :
    (C a + C b*X + C c*P).natDegree = P.natDegree := by
  have hh := low_bound a b
  rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul hc]
  rw [natDegree_C_mul hc]
  omega

theorem over_expression (h : Over K P) {a : ℂ} (ha : a ∈ K) (q r : ℚ) :
    Over K (C a + C (q : ℂ)*X + C (r : ℂ)*P) :=
  ((Over.const ha).add ((Over.const (rational_in _ q)).mul (Over.var K))).add
    ((Over.const (rational_in _ r)).mul h)

namespace Point

variable (p : Point t)

theorem independent (hk : Full K) (ht : t ∉ K) {q r : ℚ}
    (he : (q : ℂ)*t + (r : ℂ)*p.y ∈ K) : q=0 ∧ r=0 := by
  have hr : r = 0 := by
    by_contra hn
    have hh := (over_expression (p.alg.mono (numbers_le hk)) (K.zero_mem) q r).eq_of_eval
      (Over.const he) hk ht (by simp [y])
    have h := congrArg Polynomial.natDegree hh
    rw [high_degree p.high _ _ (Rat.cast_ne_zero.mpr hn),natDegree_C] at h
    have := p.high
    omega
  refine ⟨?_,hr⟩
  by_contra hn
  rw [hr,Rat.cast_zero,zero_mul,add_zero] at he
  have h := K.div_mem he (rational_in _ q)
  rw [mul_div_cancel_left₀ _ (Rat.cast_ne_zero.mpr hn)] at h
  exact ht h

def inputs (i : Bool) := if i then t else p.y

theorem independent_mod (hk : Full K) (ht : t ∉ K) :
    IndependentMod K.toSubmodule p.inputs := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  rw [Fintype.sum_bool] at h
  have he : K.toSubmodule.mkQ (g true • t + g false • p.y) = 0 := by
    rw [map_add,map_smul,map_smul]
    exact h
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Rat.smul_def,Rat.smul_def] at he
  obtain ⟨a,b⟩ := p.independent hk ht (q := g true) (r := g false) he
  cases i with
  | false => exact b
  | true => exact a

theorem assign (hk : Full K) (ht : t ∉ K) (v w : ℂ) :
    ∃ f : ℂ →ₗ[ℚ] ℂ, (∀ x ∈ K, f x = 0) ∧ f t = v ∧ f p.y = w := by
  obtain ⟨f,hf,h⟩ := (p.independent_mod hk ht).assign (fun i => if i then v else w)
  exact ⟨f,hf,h true,h false⟩

end Point

end MathLab.Outer

