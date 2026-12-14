module

public import MathLab.BlockCurve

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Outer (still still_apply gapAt readAt defect defect_apply)

theorem recover {x y : I → ℂ} {j : I} (he : ∑ i, x i = ∑ i, y i)
    (h : ∀ i, i ≠ j → x i = y i) : ∀ i, x i = y i := by
  intro i
  by_cases hi : i = j
  · subst i
    have hh : ∑ k ∈ Finset.univ.erase j, x k = ∑ k ∈ Finset.univ.erase j, y k :=
      Finset.sum_congr rfl fun k hk => h k (Finset.mem_erase.mp hk).1
    rw [← Finset.add_sum_erase _ x (Finset.mem_univ j),
      ← Finset.add_sum_erase _ y (Finset.mem_univ j),hh] at he
    exact add_right_cancel he
  exact h i hi

namespace Form
variable (p : Form I)

theorem du {d : Delta} (ht : d p.t = 0) (i : I) : d (p.u i) = p.a i * d (exp (p.z i)) := by
  have h := p.fixed_coeff ht i
  rw [u,d.leibniz,h,smul_zero,add_zero,smul_eq_mul]

theorem sum_du (d : Delta) : ∑ i, d (p.u i) = 0 := by
  rw [← map_sum,p.sum_u,d.map_one_eq_zero]

theorem du_zero {d : Delta} (ht : d p.t = 0) (i : I) : d (p.u i) = 0 ↔ d (exp (p.z i)) = 0 := by
  rw [p.du ht,mul_eq_zero,or_iff_right (p.nz i)]

/-- Choose an omitted output. Record the primary input at that position. -/
def value (j i : I) : ℂ := if i = j then p.t else exp (p.z i)

theorem force {j : I} {d : Delta} (h : ∀ i, d (p.value j i) = 0) :
    ∀ i, defect d (p.z i) = 0 := by
  have ht : d p.t = 0 := by simpa [value] using h j
  have hu : ∀ i, d (p.u i) = 0 := by
    apply recover (j := j) (x := fun i => d (p.u i)) (y := fun _ => 0)
    · rw [p.sum_du,Finset.sum_const_zero]
    intro i hi
    exact (p.du_zero ht i).mpr (by simpa [value,hi] using h i)
  intro i
  rw [defect_apply,p.moves ht,(p.du_zero ht i).mp (hu i),zero_div,sub_zero]

/-- On the subspace of derivations fixing K, the two measurements
have equal kernels. The first measurement is onto. -/
theorem readings (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∉ K) (j : I) :
    (∀ v : I → ℂ, ∃ d : still K, ∀ i, d.val (p.value j i) = v i) ∧
    ∀ d : still K, (∀ i, defect d.val (p.z i) = 0) → ∀ i, d.val (p.value j i) = 0 := by
  let V : still K →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i => readAt K (p.value j i)
  let B : still K →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i => gapAt K (p.z i)
  have h0 : V.ker ≤ B.ker := by
    intro d he
    apply LinearMap.mem_ker.mpr
    exact funext (p.force (j := j) (d := d.val) (congrFun (LinearMap.mem_ker.mp he)))
  have h1 : ∀ x, x ∈ B.range := by
    intro x
    obtain ⟨f,hf,he⟩ := p.assign hk ht x
    obtain ⟨d,h⟩ := hd f.toAddMonoidHom
    have hu := r.kill d (fun y hy => (h y).trans (hf y (r.inside hy)))
    exact ⟨⟨d,fun _ hx => hu _ hx⟩,funext fun i => (h _).trans (he i)⟩
  obtain ⟨h2,h3⟩ := equal_readings V B h0 (fun _ _ => h1 _)
  constructor
  · intro v
    obtain ⟨d,h⟩ := (show v ∈ V.range from h2.symm ▸ h1 v)
    exact ⟨d,congrFun h⟩
  · intro d h
    have hb : d ∈ B.ker := LinearMap.mem_ker.mpr (funext h)
    rw [← h3] at hb
    exact congrFun (LinearMap.mem_ker.mp hb)

end Form
end MathLab.Blocks

