import MathLab.RankOne
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! The condition F T^j F = 0 makes the delay intrinsic. A closed invariant subspace supplies a rank-one map with every such product zero. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H}

theorem first_product (φ : H →L[ℂ] ℂ) (x : H) (T : H →L[ℂ] H) (j : ℕ) :
    (φ.smulRight x) * T^j * (φ.smulRight x) = φ ((T^j) x) • φ.smulRight x := by
  ext y
  simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, smul_apply,
    map_smul, smul_smul]
  rw [mul_comm]

theorem vanish_iff (hx : x ≠ 0) (hf : φ ≠ 0) (T : H →L[ℂ] H) (j : ℕ) :
    (φ.smulRight x) * T^j * (φ.smulRight x) = 0 ↔ φ ((T^j) x) = 0 := by
  have hn : φ.smulRight x ≠ 0 := by
    intro he
    apply hf
    ext y
    have hu : φ y • x = 0 := DFunLike.congr_fun he y
    exact (smul_eq_zero.mp hu).resolve_right hx
  rw [first_product, smul_eq_zero, or_iff_left hn]

theorem rank_one (hx : x ≠ 0) (hf : φ ≠ 0) :
    Module.rank ℂ (LinearMap.range (φ.smulRight x).toLinearMap) = 1 := by
  have hn : ∃ y, φ y ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  obtain ⟨y,hy⟩ := hn
  have he : LinearMap.range (φ.smulRight x).toLinearMap = Submodule.span ℂ {x} := by
    ext z
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨φ u,rfl⟩
    · rintro ⟨a,rfl⟩
      refine ⟨(a/φ y) • y,?_⟩
      change φ ((a/φ y) • y) • x = _
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
  rw [Module.rank_eq_one_iff_finrank_eq_one, he, finrank_span_singleton hx]

theorem from_middle (hm : ¬ NoMiddle T) :
    ∃ (x : H) (φ : H →L[ℂ] ℂ), x ≠ 0 ∧ φ ≠ 0 ∧ ∀ j : ℕ, φ ((T^j) x) = 0 := by
  unfold NoMiddle at hm
  push Not at hm
  obtain ⟨M, hM, hi, hb, ht⟩ := hm
  obtain ⟨x, hxm, hx⟩ := M.ne_bot_iff.mp hb
  have hn : ∃ y, y ∉ M := by
    by_contra! h
    exact ht (Submodule.eq_top_iff'.mpr h)
  obtain ⟨y, hy⟩ := hn
  have hu : M.mkQL y ≠ 0 := by
    exact mt (Submodule.Quotient.mk_eq_zero M).mp hy
  obtain ⟨ψ,_,hψ⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hu)
  refine ⟨x, ψ.comp M.mkQL, hx, ?_, ?_⟩
  · intro he
    have hv : ψ (M.mkQL y) = 0 := DFunLike.congr_fun he y
    apply (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
    exact hψ.symm.trans hv
  · intro j
    have hv : (T^j) x ∈ M := by
      induction j with
      | zero => simpa
      | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hi _ ih
    have he : M.mkQL ((T^j) x) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hv
    rw [ContinuousLinearMap.comp_apply, he, map_zero]

end MathLab.Delay
