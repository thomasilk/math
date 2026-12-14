module

public import MathLab.OuterRank

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {t x : ℂ} {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}

def defect (d : Delta) : ℂ →+ ℂ := d.toLinearMap.toAddMonoidHom - rate d

theorem defect_apply (d : Delta) (x : ℂ) : defect d x = d x - d (exp x) / exp x := rfl

def still (K : IntermediateField ℚ ℂ) : Submodule ℂ Delta where
  carrier := {d | K ≤ constants d}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro d e hd he x hx
    have hu : d x = 0 := hd hx
    have hv : e x = 0 := he hx
    change (d+e) x = 0
    rw [Derivation.add_apply,hu,hv,add_zero]
  smul_mem' := by
    intro a d hd x hx
    have hu : d x = 0 := hd hx
    change (a • d) x = 0
    rw [Derivation.smul_apply,hu,smul_zero]

theorem still_apply (d : still K) (h : x ∈ K) : d.val x = 0 := d.property h

def readAt (K : IntermediateField ℚ ℂ) (x : ℂ) : still K →ₗ[ℂ] ℂ where
  toFun d := d.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gapAt (K : IntermediateField ℚ ℂ) (x : ℂ) : still K →ₗ[ℂ] ℂ where
  toFun d := defect d.val x
  map_add' d e := by
    change (d.val + e.val) x - (d.val + e.val) (exp x) / exp x =
      d.val x - d.val (exp x) / exp x + (e.val x - e.val (exp x) / exp x)
    rw [Derivation.add_apply,Derivation.add_apply,add_div]
    ring
  map_smul' a d := by
    change (a • d.val) x - (a • d.val) (exp x) / exp x = a • (d.val x - d.val (exp x) / exp x)
    rw [Derivation.smul_apply,Derivation.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    ring

namespace Point

variable (p : Point t)
include p

theorem force {d : Delta} (hx : d t = 0) (hu : d (exp t) = 0) :
    defect d t = 0 ∧ defect d p.y = 0 := by
  have hv := p.pair d
  rw [p.du,p.dv,hu,mul_zero,zero_add] at hv
  have hy := (mul_eq_zero.mp hv).resolve_left p.hb
  rw [defect_apply,defect_apply,hu,hy,p.move hx,hx,zero_div,zero_div,sub_zero]
  exact ⟨rfl,rfl⟩

theorem readings (hd : Discrepancy) (r : Rigid M K) (hk : Full K) (ht : t ∉ K) :
    (∀ a b : ℂ, ∃ d : still K, d.val t = a ∧ d.val (exp t) = b) ∧
    ∀ d : still K, defect d.val t = 0 → defect d.val p.y = 0 →
      d.val t = 0 ∧ d.val (exp t) = 0 := by
  let V := (readAt K t).prod (readAt K (exp t))
  let B := (gapAt K t).prod (gapAt K p.y)
  have h1 : V.ker ≤ B.ker := by
    intro d he
    have hh : (d.val t,d.val (exp t)) = (0,0) := LinearMap.mem_ker.mp he
    have h := p.force (congrArg Prod.fst hh) (congrArg Prod.snd hh)
    exact LinearMap.mem_ker.mpr (Prod.ext h.1 h.2)
  have h2 : ∀ x, x ∈ B.range := by
    rintro ⟨a,b⟩
    obtain ⟨f,hf,ha,hb⟩ := p.assign hk ht a b
    obtain ⟨d,h⟩ := hd f.toAddMonoidHom
    have hu := r.kill d (fun x hx => (h x).trans (hf _ (r.inside hx)))
    exact ⟨⟨d,fun _ hx => hu _ hx⟩,Prod.ext ((h _).trans ha) ((h _).trans hb)⟩
  obtain ⟨hi,he⟩ := equal_readings V B h1 (fun _ _ => h2 _)
  constructor
  · intro a b
    obtain ⟨d,h⟩ := (show (a,b) ∈ V.range from hi.symm ▸ h2 (a,b))
    exact ⟨d,congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro d hx hy
    have hh : d ∈ B.ker := LinearMap.mem_ker.mpr (Prod.ext hx hy)
    rw [← he] at hh
    exact ⟨congrArg Prod.fst (LinearMap.mem_ker.mp hh),congrArg Prod.snd (LinearMap.mem_ker.mp hh)⟩

end Point

end MathLab.Outer

