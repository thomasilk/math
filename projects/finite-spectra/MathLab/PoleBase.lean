import MathLab.Exceptional

/-! Fix a scalar reading φ and vary the vector fed back. Keep the unperturbed operator T fixed. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def add (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) : H →L[ℂ] H :=
  T + φ.smulRight x

def det (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (z : ℂ) : ℂ :=
  1 - response T φ x z

def eig (T : H →L[ℂ] H) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ Module.End.HasEigenvalue T.toLinearMap z}

@[simp] theorem feedback (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x v : H) :
    add T φ x v = T v + φ v • x := rfl

@[simp] theorem det_zero (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) :
    det T φ x 0 = 1 := by simp [det, response]

theorem add_diff (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x y v : H) :
    add T φ x v = add T φ y v + φ v • (x-y) := by
  rw [feedback,feedback,smul_sub]
  abel

theorem det_add (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x y : H) (z : ℂ) :
    det T φ (x+y) z = det T φ x z + det T φ y z - 1 := by
  simp only [det,response,entry,map_add]
  ring

theorem det_smul (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (z c : ℂ) :
    det T φ (c • x) z = 1 + c * (det T φ x z - 1) := by
  simp only [det,response,entry,map_smul,smul_eq_mul]
  ring

variable [CompleteSpace H]

theorem entire (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) :
    Differentiable ℂ (det T φ x) :=
  (differentiable_const _).sub (h.response_diff φ x)

theorem center_iff (h : Quasi T) :
    Quasi (add T φ x) ↔ ∀ z, det T φ x z ≠ 0 := by
  unfold add
  rw [h.add_iff]
  simp only [det, ne_eq, sub_eq_zero, eq_comm (a:=(1:ℂ))]

theorem cancel (h : Quasi T) {a : ℂ} (v : H) :
    U T a (v - a • T v) = v := by
  simpa only [mul_apply_eq_comp,sub_apply,one_apply_eq_self,smul_apply] using
    congrArg (fun S : H →L[ℂ] H => S v) (h.U_right a)

theorem solve (h : Quasi T) {a : ℂ} (v : H) :
    U T a v - a • T (U T a v) = v := by
  simpa only [mul_apply_eq_comp,sub_apply,one_apply_eq_self,smul_apply] using
    congrArg (fun S : H →L[ℂ] H => S v) (h.U_left a)

theorem singular_iff (h : Quasi T) (a : ℂ) :
    det T φ x a = 0 ↔ a⁻¹ ∈ eig (add T φ x) := by
  constructor
  · intro ha
    exact h.eigenvalue (sub_eq_zero.mp ha).symm
  rintro ⟨ha, he⟩
  have haz : a ≠ 0 := fun e => ha (by rw [e, inv_zero])
  obtain ⟨v,hv,hne⟩ := he.exists_hasEigenvector
  have ht : T v + φ v • x = a⁻¹ • v := Module.End.mem_eigenspace_iff.mp hv
  have hu : v - a • T v = (a * φ v) • x := by
    have hh := congrArg (fun w : H => a • w) ht
    rw [smul_inv_smul₀ haz,smul_add, smul_smul] at hh
    exact sub_eq_iff_eq_add'.mpr hh.symm
  have heq : v = (a * φ v) • U T a x := by
    conv_lhs => rw [← cancel h (a:=a) v, hu, map_smul]
  have hv0 : φ v ≠ 0 := by
    intro hz
    rw [hz,mul_zero,zero_smul] at heq
    exact hne heq
  have hc := congrArg φ heq
  simp only [map_smul, smul_eq_mul] at hc
  apply mul_left_cancel₀ hv0
  unfold det response entry
  linear_combination hc

theorem eigen_iff (h : Quasi T) (a : ℂ) :
    a ∈ eig (add T φ x) ↔ det T φ x a⁻¹ = 0 := by
  rw [singular_iff h, inv_inv]

theorem finite_iff (h : Quasi T) :
    (eig (add T φ x)).Finite ↔ {z | det T φ x z = 0}.Finite := by
  constructor
  · intro hfin
    apply (hfin.image Inv.inv).subset
    exact fun z hz => ⟨z⁻¹,(singular_iff h z).mp hz,inv_inv z⟩
  intro hfin
  apply (hfin.image Inv.inv).subset
  exact fun z hz => ⟨z⁻¹,(eigen_iff h z).mp hz,inv_inv z⟩

end MathLab.Pole
