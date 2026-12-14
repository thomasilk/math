import MathLab.PoleBase

/-! Brauer’s rank-one eigenvalue shift with one fixed functional. Put a selected eigenvalue at zero and relate the two scalar functions. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

/-- Moving 0 to `a⁻¹` (or undoing that operation). -/
structure Step (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (a : ℂ) (x y : H) (u : H) : Prop where
  nz : a ≠ 0
  norm : φ u = -1
  next : T u = y
  diff : x = y - a⁻¹ • u

variable {a : ℂ}

theorem Step.kill (s : Step T φ a x y u) : add T φ y u = 0 := by
  rw [feedback,s.norm,s.next,neg_one_smul,add_neg_cancel]

theorem Step.lower (s : Step T φ a x y u) (v : H) :
    add T φ v u = y - v := by
  rw [feedback,s.norm,s.next,neg_one_smul,sub_eq_add_neg]

theorem Step.up (s : Step T φ a x y u) (v : H)
    (hu : ((add T φ v)^n) (y-v) = 0) : ((add T φ v)^(n+1)) (x-v) = 0 := by
  have he : x - v = y - v - a⁻¹ • u := by rw [s.diff]; abel
  rw [he,map_sub,map_smul,pow_succ',mul_apply_eq_comp,hu,map_zero,
    ← pow_succ',pow_succ,mul_apply_eq_comp,s.lower,hu,smul_zero,sub_zero]

variable [CompleteSpace H]

theorem Step.factor (s : Step T φ a x y u) (h : Quasi T) (z : ℂ) :
    det T φ x z = (1 - z * a⁻¹) * det T φ y z := by
  have hs := h.step φ u z
  rw [s.norm,s.next] at hs
  rw [s.diff]
  simp only [det,response,entry,map_sub,map_smul,smul_eq_mul]
  unfold entry at hs
  linear_combination z*a⁻¹*hs

theorem strip (h : Quasi T) (ha : det T φ x a = 0) :
    ∃ (y u : H), Step T φ a x y u := by
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  have he : a * φ (U T a x) = 1 := (sub_eq_zero.mp ha).symm
  let u := (-a) • U T a x
  refine ⟨T u,u,hn,?_,rfl,?_⟩
  · rw [show u = (-a) • U T a x from rfl, map_smul,smul_eq_mul,neg_mul,he]
  · unfold u
    rw [map_smul, neg_smul,neg_smul,smul_neg,inv_smul_smul₀ hn,sub_neg_eq_add,add_comm]
    simpa only [sub_eq_add_neg] using (solve h (a:=a) x).symm

/-- If the vector is a sum of finitely many levels over a center, stripping
one zero lowers the number of levels by one. -/
theorem Step.down (s : Step T φ a x y u) (v : H) (hv : Quasi (add T φ v))
    (hu : ((add T φ v)^(n+1)) (x-v) = 0) : ((add T φ v)^n) (y-v) = 0 := by
  let S := add T φ v
  have he : x-v = S u - a⁻¹ • u := by
    unfold S
    rw [s.diff,s.lower]; abel
  have heq : S ((S^(n+1)) u) = a⁻¹ • (S^(n+1)) u := by
    rw [he,map_sub,map_smul] at hu
    change (S^(n+1)) (S u) - a⁻¹ • (S^(n+1)) u = 0 at hu
    rw [← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp] at hu
    exact sub_eq_zero.mp hu
  rw [← s.lower v,← mul_apply_eq_comp,← pow_succ]
  have hc := cancel hv (a:=a) ((S^(n+1)) u)
  change U S a (_ - a • S _) = _ at hc
  rw [heq,smul_inv_smul₀ s.nz,sub_self,map_zero] at hc
  exact hc.symm

end MathLab.Pole
