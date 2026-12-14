module

public import MathLab.BlockDescent

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


open Outer (defect defect_apply)

namespace Form
variable (p : Form I)

def enlarge (M : Submodule ℚ ℂ) : Submodule ℚ ℂ where
  carrier := {x | ∃ c ∈ M, ∃ g : I → ℚ, x = c + ∑ i, g i • p.z i}
  zero_mem' := ⟨0,M.zero_mem,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨c,hc,f,rfl⟩ ⟨b,hb,g,rfl⟩
    refine ⟨c+b,M.add_mem hc hb,f+g,?_⟩
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro a _ ⟨c,hc,f,rfl⟩
    refine ⟨a • c,M.smul_mem a hc,a • f,?_⟩
    simp only [smul_add,Finset.smul_sum,Pi.smul_apply,smul_smul,smul_eq_mul]

theorem old (M : Submodule ℚ ℂ) : M ≤ p.enlarge M :=
  fun x hx => ⟨x,hx,0,by simp⟩

theorem new (M : Submodule ℚ ℂ) (i : I) : p.z i ∈ p.enlarge M := by
  refine ⟨0,M.zero_mem,fun j => if i = j then (1:ℚ) else 0,?_⟩
  rw [zero_add,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hji
    simp [hji.symm]

theorem by_parts (f : ℂ →+ ℂ) (hc : ∀ c ∈ M, f c = 0) (hz : ∀ i, f (p.z i) = 0) :
    ∀ x ∈ p.enlarge M, f x = 0 := by
  rintro _ ⟨c,hc',g,rfl⟩
  simp only [map_add,hc _ hc',map_sum,map_rat_smul,hz,smul_zero,Finset.sum_const_zero,zero_add]

/-- Common constants of all derivations fixing K, the input and the weighted outputs. -/
def extend (K : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  sInf (constants '' {d : Delta | K ≤ constants d ∧ d p.t = 0 ∧ ∀ i, d (p.u i) = 0})

theorem mem {x : ℂ} : x ∈ p.extend K ↔
    ∀ d : Delta, K ≤ constants d → d p.t = 0 → (∀ i, d (p.u i) = 0) → d x = 0 := by
  rw [extend,IntermediateField.mem_sInf]
  constructor
  · intro h d hd ht hu
    exact h _ ⟨d,⟨hd,ht,hu⟩,rfl⟩
  · rintro h _ ⟨d,⟨hd,ht,hu⟩,rfl⟩
    exact h d hd ht hu

theorem le_extend (K : IntermediateField ℚ ℂ) : K ≤ p.extend K :=
  fun _ hx => p.mem.mpr fun _ h _ _ => h hx

theorem main_mem (K : IntermediateField ℚ ℂ) : p.t ∈ p.extend K :=
  p.mem.mpr fun _ _ ht _ => ht

theorem value_mem (K : IntermediateField ℚ ℂ) (j i : I) : p.value j i ∈ p.extend K := by
  unfold value
  split
  · exact p.main_mem K
  exact p.mem.mpr fun d _ ht hu => (p.du_zero ht i).mp (hu i)

theorem extend_full (K : IntermediateField ℚ ℂ) : Full (p.extend K) := by
  intro x hx
  apply p.mem.mpr
  intro d hd ht hu
  exact root_zero d x hx fun i => p.mem.mp
    ((minpoly (p.extend K) x).coeff i).property d hd ht hu

theorem rigid_extend (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : p.t ∉ K) :
    Rigid (p.enlarge M) (p.extend K) := by
  have hi : p.enlarge M ≤ (p.extend K).toSubmodule := by
    intro x hx
    exact p.mem.mpr fun d h h0 _ => p.by_parts d.toLinearMap.toAddMonoidHom
      (fun _ ha => h (r.inside ha)) (p.moves h0) x hx
  refine ⟨hi,?_,?_⟩
  · intro x hx
    apply p.mem.mpr
    intro d he h0 hu
    have hm (z : ℂ) (hz : z ∈ M) : defect d z = 0 := by
      have h2 : d z = 0 := he (r.inside hz)
      have h3 : d (exp z) = 0 := he (r.outputs z hz)
      rw [defect_apply,h2,h3,zero_div,sub_zero]
    have hy (i : I) : defect d (p.z i) = 0 := by
      rw [defect_apply,p.moves h0,(p.du_zero h0 i).mp (hu i),zero_div,sub_zero]
    have hh := p.by_parts (defect d) hm hy x hx
    have h1 := p.mem.mp (hi hx) d he h0 hu
    rw [defect_apply,h1,zero_sub,neg_eq_zero] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (exp_ne_zero _)
  · intro d he x hx
    have h1 : K ≤ constants d :=
      fun _ ha => r.kill d (fun _ hb => he _ (p.old _ hb)) _ ha
    obtain ⟨hy,hu⟩ := p.locked hd r hk ht ⟨d,h1⟩ (fun i => he _ (p.new M i))
    exact p.mem.mp hx d h1 hy hu

end Form
end MathLab.Blocks

