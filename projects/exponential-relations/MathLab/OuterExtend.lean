module

public import MathLab.OuterVelocity

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {t x : ℂ} {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}

/-- Common constants of all derivations that kill K, t and exp t. -/
def extend (K : IntermediateField ℚ ℂ) (t : ℂ) : IntermediateField ℚ ℂ :=
  sInf (constants '' {d : Delta | K ≤ constants d ∧ d t = 0 ∧ d (exp t) = 0})

theorem in_extend : x ∈ extend K t ↔ ∀ d : Delta, K ≤ constants d →
    d t = 0 → d (exp t) = 0 → d x = 0 := by
  rw [extend,IntermediateField.mem_sInf]
  constructor
  · intro h d hd h0 he
    exact h _ ⟨d,⟨hd,h0,he⟩,rfl⟩
  · rintro h _ ⟨d,⟨hd,h0,he⟩,rfl⟩
    exact h d hd h0 he

theorem le_extend : K ≤ extend K t :=
  fun _ hx => in_extend.mpr fun _ h _ _ => h hx

theorem mem_extend (K : IntermediateField ℚ ℂ) (t : ℂ) : t ∈ extend K t :=
  in_extend.mpr fun _ _ h _ => h

theorem out_extend (K : IntermediateField ℚ ℂ) (t : ℂ) : exp t ∈ extend K t :=
  in_extend.mpr fun _ _ _ h => h

theorem extend_full (K : IntermediateField ℚ ℂ) (t : ℂ) : Full (extend K t) := by
  intro x hx
  apply in_extend.mpr
  intro d hd hu hv
  exact root_zero d x hx fun i => in_extend.mp
    ((minpoly (extend K t) x).coeff i).property d hd hu hv

/-- The rational span of the old inputs and the two new inputs. -/
def enlarge (M : Submodule ℚ ℂ) (x y : ℂ) : Submodule ℚ ℂ where
  carrier := {z | ∃ a ∈ M, ∃ q r : ℚ, z = a + q • x + r • y}
  zero_mem' := ⟨0,M.zero_mem,0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,q,r,rfl⟩ ⟨b,hb,u,v,rfl⟩
    refine ⟨a+b,M.add_mem ha hb,q+u,r+v,?_⟩
    rw [add_smul,add_smul]
    abel
  smul_mem' := by
    rintro k _ ⟨a,ha,q,r,rfl⟩
    refine ⟨k • a,M.smul_mem k ha,k*q,k*r,?_⟩
    rw [smul_add,smul_add,mul_smul,mul_smul]

theorem enlarge_left (M : Submodule ℚ ℂ) (x y : ℂ) : x ∈ enlarge M x y :=
  ⟨0,M.zero_mem,1,0,by simp⟩

theorem enlarge_right (M : Submodule ℚ ℂ) (x y : ℂ) : y ∈ enlarge M x y :=
  ⟨0,M.zero_mem,0,1,by simp⟩

theorem le_enlarge (x y : ℂ) : M ≤ enlarge M x y :=
  fun a ha => ⟨a,ha,0,0,by simp⟩

theorem by_three {x y : ℂ} (f : ℂ →+ ℂ)
    (hf : ∀ z ∈ M, f z = 0) (hx : f x = 0) (hy : f y = 0) :
    ∀ z ∈ enlarge M x y, f z = 0 := by
  rintro _ ⟨a,ha,q,r,rfl⟩
  rw [map_add,map_add,hf _ ha,map_rat_smul,map_rat_smul,hx,hy,smul_zero,smul_zero,
    add_zero,add_zero]

namespace Point
variable (p : Point t)

theorem rigid_extend (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : t ∉ K) :
    Rigid (enlarge M t p.y) (extend K t) := by
  have hi : enlarge M t p.y ≤ (extend K t).toSubmodule := by
    intro z hz
    apply in_extend.mpr
    intro d h h0 _
    exact by_three d.toLinearMap.toAddMonoidHom (M := M)
      (fun a ha => h (r.inside ha)) h0 (p.move h0) z hz
  refine ⟨hi,?_,?_⟩
  · intro z hz
    apply in_extend.mpr
    intro d h h0 h1
    have hm (a : ℂ) (ha : a ∈ M) : defect d a = 0 := by
      have h2 : d a = 0 := h (r.inside ha)
      have h3 : d (exp a) = 0 := h (r.outputs a ha)
      rw [defect_apply,h2,h3,zero_div,sub_zero]
    have ⟨h4,h5⟩ := p.force h0 h1
    have he := by_three (defect d) hm h4 h5 z hz
    have hh := in_extend.mp (hi hz) d h h0 h1
    rw [defect_apply,hh,zero_sub,neg_eq_zero] at he
    exact (div_eq_zero_iff.mp he).resolve_right (exp_ne_zero _)
  · intro d h z hz
    have hh : K ≤ constants d := fun _ ha => r.kill d
      (fun _ h0 => h _ (le_enlarge t p.y h0)) _ ha
    have ⟨h0,h1⟩ := (p.readings hd r hk ht).2 ⟨d,hh⟩
      (h _ (enlarge_left _ _ _)) (h _ (enlarge_right _ _ _))
    exact in_extend.mp hz d hh h0 h1

end Point

end MathLab.Outer

