module

public import MathLab.WaveResponse

/-! Equal multipliers force the same rational line. Degrees then force
the same index, and leading coefficients force equality up to sign. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Polynomial

variable {x y : ℂ} {n m : ℕ}

theorem gain_line (hd : Discrepancy) (hx : Resonates n x) (hn : 0 < n)
    (hy : Resonates m y) (hm : 0 < m) (he : gain n x = gain m y) :
    x ∈ Submodule.span ℚ ({y} : Set ℂ) := by
  by_contra ht
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem ht
  have fy : f y = 0 := hk (Submodule.subset_span (Set.mem_singleton y))
  let g := (algebraMap ℚ ℂ).toAddMonoidHom.comp f.toAddMonoidHom
  obtain ⟨d,h⟩ := hd g
  change ∀ z, d z - rate d z = algebraMap ℚ ℂ (f z) at h
  have hz : d y = 0 := by rw [hy.response hm d,h,fy,map_zero,mul_zero]
  have hw : d x = 0 := by
    rw [← hx.gain_fixed_iff hn hd d,he,hy.gain_fixed_iff hm hd d]
    exact hz
  have hr := hx.response hn d
  rw [h,hw] at hr
  exact mul_ne_zero hx.gain_ne ((map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr hf) hr.symm

theorem self_scale (hn : 0 < n) {q : ℚ} (hq : q ≠ 0)
    (he : M n = (M m).comp (C q * X)) : n = m ∧ (q = 1 ∨ q = -1) := by
  have hd := congrArg natDegree he
  rw [natDegree_comp,natDegree_C_mul hq,natDegree_X,mul_one,m_degree,m_degree] at hd
  have hnm : n = m := by omega
  subst m
  have ha := congrArg leadingCoeff he
  rw [leadingCoeff_comp (by rw [natDegree_C_mul hq,natDegree_X];decide),
      leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one,m_degree] at ha
  have nh : (M n).leadingCoeff ≠ 0 := by
    intro ht
    exact deg_pos hn (by rw [leadingCoeff_eq_zero.mp ht,natDegree_zero])
  have hh : (q^2)^n = 1 := by
    rw [← pow_mul,two_mul]
    exact mul_left_cancel₀ nh (by rw [mul_one];exact ha.symm)
  have he' : q^2 = (1:ℚ)^2 := by
    rw [one_pow];exact (pow_eq_one_iff_of_nonneg (sq_nonneg q) hn.ne').mp hh
  exact ⟨rfl,sq_eq_sq_iff_eq_or_eq_neg.mp he'⟩

theorem gain_identifies (hd : Discrepancy) (hx : Resonates n x) (hn : 0 < n)
    (hy : Resonates m y) (hm : 0 < m) (he : gain n x = gain m y) :
    n = m ∧ (x = y ∨ x = -y) := by
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (gain_line hd hx hn hy hm he)
  have hv : q ≠ 0 := by
    intro eq
    exact hx.1 (by rw [← hq,eq,zero_smul])
  rw [Rat.smul_def] at hq
  have hg : (q:ℂ)*x⁻¹ = y⁻¹ := by
    have hu : (q:ℂ) ≠ 0 := by exact_mod_cast hv
    rw [← hq]
    field_simp
  have hp : M n = (M m).comp (C q*X) := by
    apply transcendental_iff_injective.mp (hx.trans_inv hn hd)
    rw [aeval_comp,map_mul,aeval_C,aeval_X,eq_ratCast,hg]
    exact he
  obtain ⟨hm,hq'⟩ := self_scale hn hv hp
  refine ⟨hm,?_⟩
  rcases hq' with rfl|rfl <;> simp [← hq]

end MathLab.Waves

