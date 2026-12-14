import MathLab.PoleFamily

/-! Finite-dimensional changes make sense even when T has a kernel. The orbit of a vector killed by a power spans a finite-dimensional invariant subspace. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def ends (S : H →L[ℂ] H) (v : H) : Prop := ∃ k : ℕ, (S^k) v = 0

@[simp] theorem ends_zero (S : H →L[ℂ] H) : ends S 0 := ⟨0,map_zero _⟩

theorem ends.add (hu : ends S u) (hv : ends S v) : ends S (u+v) := by
  obtain ⟨j,hj⟩ := hu
  obtain ⟨k,hk⟩ := hv
  exact ⟨max j k,by rw [map_add,lift_kill hj (le_max_left _ _),
    lift_kill hk (le_max_right _ _),zero_add]⟩

theorem ends.sub (hu : ends S u) (hv : ends S v) : ends S (u-v) := by
  obtain ⟨j,hj⟩ := hu
  obtain ⟨k,hk⟩ := hv
  exact ⟨max j k,by rw [map_sub,lift_kill hj (le_max_left _ _),
    lift_kill hk (le_max_right _ _),sub_zero]⟩

theorem ends.smul (hv : ends S v) (a : ℂ) : ends S (a • v) := by
  obtain ⟨k,hk⟩ := hv
  exact ⟨k,by rw [map_smul,hk,smul_zero]⟩

theorem ends.step (hv : ends S v) : ends S (S v) := by
  obtain ⟨k,hk⟩ := hv
  exact ⟨k,by rw [← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp,hk,map_zero]⟩

theorem ends.finite (hv : ends S v) :
    ∃ M : Submodule ℂ H, FiniteDimensional ℂ M ∧ v ∈ M ∧ inside S M := by
  obtain ⟨k,hk⟩ := hv
  induction k generalizing v with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hk
    subst v
    exact ⟨⊥,inferInstance,Submodule.zero_mem _,fun v hv => by
      simp at hv; simp [hv]⟩
  | succ k ih =>
    rw [pow_succ,mul_apply_eq_comp] at hk
    obtain ⟨M,hM,he,hs⟩ := ih hk
    let V := Submodule.span ℂ ({v} : Set H)
    refine ⟨M ⊔ V,inferInstance,Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self v),?_⟩
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_add,map_smul]
    exact Submodule.mem_sup_left (M.add_mem (hs _ ha) (M.smul_mem _ he))

theorem ends.related (hv : ends (Pole.add T φ x) (v-x)) : related T φ x v := hv.finite

theorem over.rel (h : over T φ x y) : Pole.related T φ y x := ends.related h.2

variable [CompleteSpace H]

theorem same_family (ho : over T φ x y) :
    related T φ x v ↔ over T φ v y := by
  constructor
  · intro hr
    obtain ⟨M,hM,he,hs⟩ := ho.rel.trans hr
    exact ⟨ho.1,killed ho.1 hM hs he⟩
  exact fun hv => ho.rel.symm.trans hv.rel

end MathLab.Pole
