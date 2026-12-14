import MathLab.PoleQuestion
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Two feedback vectors are related when their difference lives in a finite-dimensional invariant subspace. This test is symmetric and transitive. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def inside (S : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∀ v ∈ M, S v ∈ M

def related (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x v : H) : Prop :=
  ∃ M : Submodule ℂ H, FiniteDimensional ℂ M ∧ v-x ∈ M ∧ inside (add T φ x) M

variable {M : Submodule ℂ H}

theorem inside.swap (hs : inside (add T φ x) M) (hv : v-x ∈ M) :
    inside (add T φ v) M := by
  intro w hw
  rw [add_diff T φ v x w]
  exact M.add_mem (hs _ hw) (M.smul_mem _ hv)

theorem related.symm (h : related T φ x v) : related T φ v x := by
  obtain ⟨M,hM,he,hs⟩ := h
  exact ⟨M,hM,by rw [← neg_sub];exact M.neg_mem he,hs.swap he⟩

theorem related.trans (h : related T φ x v) (g : related T φ v y) : related T φ x y := by
  obtain ⟨M,hM,he,hs⟩ := h
  obtain ⟨N,hN,hf,ht⟩ := g
  refine ⟨M ⊔ N, inferInstance,?_,?_⟩
  · rw [← sub_add_sub_cancel y v x]
    exact Submodule.add_mem _ (Submodule.mem_sup_right hf) (Submodule.mem_sup_left he)
  intro w hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add,add_diff T φ x v b]
  have hx : x-v ∈ M := by rw [← neg_sub];exact M.neg_mem he
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hs _ ha))
    (Submodule.add_mem _ (Submodule.mem_sup_right (ht _ hb))
      (Submodule.mem_sup_left (M.smul_mem _ hx)))

theorem null_inside (S : H →L[ℂ] H) (n : ℕ) : inside S (null S n) := by
  intro v hv
  rw [mem_null,←mul_apply_eq_comp,←pow_succ,pow_succ',mul_apply_eq_comp,mem_null.mp hv,map_zero]

theorem over.related (hin : Function.Injective T) (h : over T φ x y) :
    related T φ y x := by
  obtain ⟨_,k,hk⟩ := h
  exact ⟨_,finite_null hin φ y k,hk,null_inside _ k⟩

variable [CompleteSpace H]

theorem killed (h : Quasi S) (hm : FiniteDimensional ℂ M) (hs : inside S M) (hv : v ∈ M) :
    ∃ n : ℕ, (S^n) v = 0 := by
  let f : Module.End ℂ M := S.toLinearMap.restrict hs
  have he (z : ℂ) (m : ℕ) (u : M) :
      (((f-z • 1)^m) u).val = (off S z ^ m) u.val := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ' (off S z),Module.End.mul_apply,mul_apply_eq_comp,
        LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_sub,
        Submodule.coe_smul_of_tower, off_apply]
      change S (((f-z • 1)^m) u).val - z • (((f-z • 1)^m) u).val = _
      rw [ih]
  have hu : (⊤ : Submodule ℂ M) ≤ f.maxGenEigenspace 0 := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    apply iSup_le
    intro z u hu
    by_cases hz : z = 0
    · exact hz ▸ hu
    obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hu
    have hh := he z n u
    rw [hn,Submodule.coe_zero] at hh
    have hz' : u = 0 := Subtype.ext (power_inj (off_inj h hz) n
      (hh.symm.trans (map_zero _).symm))
    exact hz'.symm ▸ (f.maxGenEigenspace 0).zero_mem
  obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp
    (hu (show (⟨v,hv⟩ : M) ∈ (⊤ : Submodule ℂ M) from Submodule.mem_top))
  have hh := he 0 n ⟨v,hv⟩
  rw [hn,Submodule.coe_zero,off,zero_smul,sub_zero] at hh
  exact ⟨n,hh.symm⟩

theorem family_iff (hin : Function.Injective T) (ho : over T φ x y) :
    related T φ x v ↔ over T φ v y := by
  constructor
  · intro hr
    obtain ⟨M,hM,he,hs⟩ := (over.related hin ho).trans hr
    exact ⟨ho.1,killed ho.1 hM hs he⟩
  exact fun hv => (over.related hin ho).symm.trans (over.related hin hv)

end MathLab.Pole
