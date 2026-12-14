module

public import MathLab.BlockReadings

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Outer (still defect)
namespace Form
variable (p : Form I)

theorem input_speed (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∉ K) (a : ℂ) :
    ∃ d : still K, d.val p.t = a := by
  obtain ⟨d,h⟩ := (p.readings hd r hk ht p.k).1 (fun _ => a)
  exact ⟨d,by simpa [value] using h p.k⟩

/-- Fix the primary input. All velocities for the weighted outputs
are possible, subject only to their sum being zero. -/
theorem velocities (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∉ K)
    (v : I → ℂ) (h : ∑ i, v i = 0) :
    ∃ d : still K, d.val p.t = 0 ∧ ∀ i, d.val (p.u i) = v i := by
  obtain ⟨d,he⟩ := (p.readings hd r hk ht p.k).1
    (fun i => if i = p.k then 0 else v i / p.a i)
  have hh0 : d.val p.t = 0 := by simpa [value] using he p.k
  refine ⟨d,hh0,?_⟩
  refine recover (j := p.k) ((p.sum_du d.val).trans h.symm) ?_
  intro i hi
  have hh : d.val (exp (p.z i)) = v i / p.a i := by simpa [value,hi] using he i
  rw [p.du hh0,hh,mul_div_cancel₀ _ (p.nz i)]

theorem locked (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∉ K)
    (d : still K) (h : ∀ i, defect d.val (p.z i) = 0) :
    d.val p.t = 0 ∧ ∀ i, d.val (p.u i) = 0 := by
  have he := (p.readings hd r hk ht p.k).2 d h
  have hh0 : d.val p.t = 0 := by simpa [value] using he p.k
  refine ⟨hh0,?_⟩
  refine recover (j := p.k) (x := fun i => d.val (p.u i)) (y := fun _ => 0)
    (by rw [p.sum_du,Finset.sum_const_zero]) ?_
  intro i hi
  exact (p.du_zero hh0 i).mpr (by simpa [value,hi] using he i)

def step (i j k : I) : ℂ := (if i = k then 1 else 0) - (if j = k then 1 else 0)

theorem step_sum (i j : I) : ∑ k, step i j k = 0 := by
  simp [step,Finset.sum_sub_distrib]

theorem step_dot (i j : I) (g : I → ℚ) :
    ∑ k, g k • step i j k = (g i : ℂ) - g j := by
  simp [step,smul_sub,Finset.sum_sub_distrib,Rat.smul_def]

theorem vary (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∉ K) (i j : I) :
    ∃ d : still K, d.val p.t = 0 ∧ ∀ k, d.val (p.u k) = step i j k :=
  p.velocities hd r hk ht _ (step_sum i j)

/-- Before using the sum over a large field, test all ordinary linear
relations over the rationals using only the algebraic numbers as base. -/
theorem u_free (hd : Discrepancy) : LinearIndependent ℚ p.u := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have hc (j : I) : g i = g j := by
    obtain ⟨d,_,he⟩ := p.vary hd numbers_rigid numbers_full p.outside_numbers i j
    have hu := congrArg d.val h
    simp only [map_sum,map_rat_smul,he,map_zero] at hu
    rw [step_dot,sub_eq_zero] at hu
    exact Rat.cast_injective hu
  have hh : (g i : ℂ) = 0 := by
    calc
      _ = g i • (∑ j, p.u j) := by rw [p.sum_u,Rat.smul_def,mul_one]
      _ = ∑ j, g i • p.u j := Finset.smul_sum ..
      _ = ∑ j, g j • p.u j := Finset.sum_congr rfl fun j _ => by rw [hc j]
      _ = 0 := h
  exact Rat.cast_eq_zero.mp hh

end Form
end MathLab.Blocks

