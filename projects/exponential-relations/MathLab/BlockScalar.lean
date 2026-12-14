module

public import MathLab.BlockPlane
public import MathLab.BlockRatios

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Outer (still)
namespace Form
variable (p : Form I)

/-- Include the vertex for the constant term of the equation. -/
def vertices := insert (0 : ℂ) (Set.range p.z)

theorem zero_mem : (0 : ℂ) ∈ p.vertices := Set.mem_insert _ _
theorem vertex (i : I) : p.z i ∈ p.vertices :=
  Set.mem_insert_of_mem _ (Set.mem_range_self i)

def fixed (x : ℂ) : Prop := ∀ d : Delta, d p.t = 0 → d x = 0

def scaled (x : ℂ) : Prop := ∃ z ∈ p.vertices, ∃ c : ℂ, p.fixed c ∧ x = c * exp z

include p in
theorem different (i : I) : ∃ j, i ≠ j := by
  by_cases h : i = p.k
  · obtain ⟨j,hj⟩ := p.other
    exact ⟨j,by rw [h];exact hj.symm⟩
  exact ⟨p.k,h⟩

theorem numerator (hd : Discrepancy) (i : I) {x : ℂ} (hx : x ≠ 0) :
    apart (x * p.u i) x := by
  intro c hc
  obtain ⟨j,hj⟩ := p.different i
  obtain ⟨d,_,he⟩ := p.vary hd numbers_rigid numbers_full p.outside_numbers i j
  have h0 : p.u i = (c : ℂ) := by
    rw [Rat.smul_def,mul_comm _ x] at hc
    exact mul_left_cancel₀ hx hc
  have h := he i
  rw [h0,Outer.kill_rat] at h
  simp [step,hj.symm] at h

theorem dot_rate (d : Delta) {i j : I} (he : ∀ k, d (p.u k) = step i j k)
    (a : I → ℚ) : d (∑ k, a k • p.u k) = ((a i - a j : ℚ) : ℂ) := by
  simp only [map_sum,map_rat_smul,he,step_dot,Rat.cast_sub]

theorem linear_rate (d : Delta) {i j : I} (he : ∀ k, d (p.u k) = step i j k)
    {x : ℂ} (h : p.linear x) : ∃ a : ℚ, d x = a := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,p.dot_rate d he a⟩

/-- A nonzero rational linear form in the outputs, whose logarithmic
derivative relative to a nonproportional linear form is a rational
combination of the individual rates, is supported at one vertex. -/
theorem classify (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∉ K)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : apart x y) (f : p.linear x) (g : p.linear y)
    (b : I → ℚ) (hb : ∀ d : still K, d.val p.t = 0 →
      d.val x / x - d.val y / y = ∑ k, b k • (d.val (p.u k) / p.u k)) :
    p.scaled x := by
  obtain ⟨a,ha⟩ := f
  by_cases hh : ∀ i, a i = a p.k
  · refine ⟨0,p.zero_mem,(a p.k : ℂ),fun d _ => Outer.kill_rat d _,?_⟩
    calc
      _ = ∑ k, a p.k • p.u k := ha.trans (Finset.sum_congr rfl fun k _ => by rw [hh k])
      _ = _ := by rw [← Finset.smul_sum,p.sum_u,Rat.smul_def,exp_zero]
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  obtain ⟨d,hs,he⟩ := p.vary hd r hk ht i p.k
  have h0 : d.val x = ((a i - a p.k : ℚ) : ℂ) := ha.symm ▸ p.dot_rate d.val he a
  have h1 : d.val x ≠ 0 := h0.symm ▸ Rat.cast_ne_zero.mpr (sub_ne_zero.mpr hi)
  have hv (l : I) : ∃ c : ℚ, d.val (p.u l) = c := by
    refine ⟨(if i = l then 1 else 0) - (if p.k = l then 1 else 0),?_⟩
    by_cases he1 : i = l <;> by_cases he2 : p.k = l <;> simp [he,step,he1,he2]
  obtain ⟨k,c,hc⟩ := diff_rate d.val hx hy h h1 ⟨_,h0⟩
    (p.linear_rate d.val he g) p.u p.u_ne hv b (hb d hs)
  refine ⟨p.z k,p.vertex k,c * p.a k,?_,by rw [hc,Rat.smul_def,u,mul_assoc]⟩
  intro D hD
  rw [D.leibniz,p.fixed_coeff hD,Outer.kill_rat,smul_zero,smul_zero,zero_add]

end Form
end MathLab.Blocks

